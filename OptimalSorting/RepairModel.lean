import OptimalSorting.CompletePrediction
import GeneralizedSorting.RepairCapSuccess

/-! Identify the list-based oracle model with the public graph, legal query
and hidden permutation used by the existing prediction-repair library. -/
namespace OptimalSorting.Repair
open Model Finset GeneralizedSorting
variable {n : ℕ} {G : Graph n}

def graph (G : Graph n) : Input n where
  Adj := G.Adj
  symm := fun _ _ h => h.symm
  loopless := fun u h => by rcases h with he | he <;> exact lt_irrefl u (G.canonical _ he)

instance : DecidableRel (graph G).Adj := fun u v => inferInstanceAs (Decidable ((u,v) ∈ G.edges ∨ (v,u) ∈ G.edges))

theorem member (h : Hidden G) (u : Vertex n) : u ∈ h.order :=
  List.mem_toFinset.mp (h.complete ▸ mem_univ _)

theorem order_nodup (h : Hidden G) : h.order.Nodup :=
  h.increasing.imp (fun {a b} hab he => (by subst b; exact lt_irrefl _ hab))

theorem order_length (h : Hidden G) : h.order.length = n := by
  rw [← List.toFinset_card_of_nodup (order_nodup h),h.complete]; simp

def perm (h : Hidden G) : Equiv.Perm (Fin n) where
  toFun u := ⟨h.order.idxOf u,(List.idxOf_lt_length_iff.mpr (member h u)).trans_eq (order_length h)⟩
  invFun i := h.order[i.val]'(i.isLt.trans_eq (order_length h).symm)
  left_inv _ := List.getElem_idxOf ..
  right_inv i := Fin.ext (List.idxOf_getElem (order_nodup h) i.val _)

def hidden (h : Hidden G) : HiddenOrder (graph G) where
  rank := perm h
  consecutive := by
    intro u v hnext
    change h.order.idxOf u + 1 = h.order.idxOf v at hnext
    have hv := List.idxOf_lt_length_iff.mpr (member h v)
    have ha := h.path.getElem (h.order.idxOf u) (by omega)
    simpa only [hnext,List.getElem_idxOf] using ha

theorem before_iff (h : Hidden G) (u v : Fin n) :
    (hidden h).Before u v ↔ h.rank u < h.rank v := by
  have forward (a b : Fin n) (hab : (perm h) a < (perm h) b) : h.rank a < h.rank b := by
    have ht := List.pairwise_iff_getElem.mp h.increasing (h.order.idxOf a) (h.order.idxOf b)
      (List.idxOf_lt_length_iff.mpr (member h a)) (List.idxOf_lt_length_iff.mpr (member h b)) hab
    simpa only [List.getElem_idxOf] using ht
  refine ⟨forward u v,?_⟩
  intro hv
  rcases lt_trichotomy (perm h u) (perm h v) with hlt | heq | hgt
  · exact hlt
  · exact ((perm h).injective heq ▸ hv).false.elim
  · exact (hv.asymm (forward _ _ hgt)).elim

def toList (p : Equiv.Perm (Fin n)) := List.ofFn p.symm

theorem toList_exact (h : Hidden G) : toList (hidden h).rank = h.order := by
  apply List.ext_getElem
  · simp [toList,order_length]
  · intro i hi hj
    simp [toList,hidden,perm]

def allEdges (G : Graph n) := G.edges.attach.toFinset

theorem mem_all (e : Edge G) : e ∈ allEdges G := by simp [allEdges]

def predictArc (pred : Edge G → Bool) (e : Edge G) := oriented e.val (pred e)

def canon (a : Arc n) := if a.1 < a.2 then a else a.swap

theorem canonical_arc (pred : Edge G → Bool) (e : Edge G) : canon (predictArc pred e) = e.val := by
  have he := G.canonical e.val e.property
  cases hp : pred e <;> simp [canon,predictArc,oriented,hp,he,he.asymm,Prod.swap]

theorem canonical_swap (a : Arc n) : canon a.swap = canon a := by
  obtain ⟨u,v⟩ := a
  rcases lt_trichotomy u v with hh | rfl | hh <;> simp_all [canon,Prod.swap,lt_asymm]

theorem predictArc_injective (pred : Edge G → Bool) : Function.Injective (predictArc pred) := by
  intro e f hh; apply Subtype.ext
  simpa only [canonical_arc] using congrArg canon hh

def prediction (pred : Edge G → Bool) : PredictedEdges (graph G) where
  arcs := (allEdges G).image (predictArc pred)
  legal := by
    rintro u v hu
    obtain ⟨e,_,he⟩ := mem_image.mp hu
    change G.Adj u v
    rcases e with ⟨⟨a,b⟩,hab⟩
    cases hp : pred ⟨(a,b),hab⟩ <;> simp [predictArc,oriented,hp] at he <;> obtain ⟨rfl,rfl⟩ := he
    · exact Or.inr hab
    · exact Or.inl hab
  asymmetric := by
    rintro u v hu hv
    obtain ⟨e,_,he⟩ := mem_image.mp hu
    obtain ⟨f,_,hf⟩ := mem_image.mp hv
    have hh : e=f := by
      apply Subtype.ext; rw [← canonical_arc pred e,← canonical_arc pred f,he,hf]
      exact (canonical_swap (u,v)).symm
    subst f
    have huv : u=v := congrArg Prod.fst (he.symm.trans hf)
    subst v
    have hcan := congrArg canon he
    rw [canonical_arc] at hcan
    have hlt := G.canonical _ e.property
    simp [hcan,canon,Prod.swap] at hlt

theorem prediction_covers (pred : Edge G → Bool) :
    ∀ u v, (graph G).Adj u v → underlyingEdges (prediction pred).arcs u v := by
  have step (u v : Fin n) (hmem : (u,v) ∈ G.edges) :
      underlyingEdges (prediction pred).arcs u v := by
    let e : Edge G := ⟨(u,v),hmem⟩
    have hm : predictArc pred e ∈ (prediction pred).arcs := mem_image_of_mem _ (mem_all e)
    cases he : pred e
    · exact Or.inr (by simpa [predictArc,oriented,he,e] using hm)
    · exact Or.inl (by simpa [predictArc,oriented,he,e] using hm)
  rintro u v (h|h)
  · exact step u v h
  · exact (step v u h).symm

theorem prediction_error (h : Hidden G) (pred : Edge G → Bool) :
    (arcErrors (hidden h) (prediction pred).arcs).card = Schedule.errorCount h (allEdges G) pred := by
  have hwrong (e : Edge G) : ¬(hidden h).Before (predictArc pred e).1 (predictArc pred e).2 ↔
      h.answer e ≠ pred e := by
    have he := G.canonical _ e.property
    have hne : h.rank e.val.1 ≠ h.rank e.val.2 := by
      rcases lt_or_gt_of_ne ((perm h).injective.ne he.ne) with hlt | hgt
      · exact ((before_iff h _ _).mp hlt).ne
      · exact ((before_iff h _ _).mp hgt).ne'
    rw [before_iff]
    cases hb : pred e <;> simp [predictArc,oriented,Hidden.answer,hb]; omega
  have hh : arcErrors (hidden h) (prediction pred).arcs =
      ((allEdges G).filter (fun e => h.answer e ≠ pred e)).image (predictArc pred) := by
    ext a
    simp only [arcErrors,prediction,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨e,he,rfl⟩,ha⟩; exact ⟨e,⟨he,(hwrong e).mp ha⟩,rfl⟩
    · rintro ⟨e,⟨he,ha⟩,rfl⟩; exact ⟨⟨e,he,rfl⟩,(hwrong e).mpr ha⟩
  rw [hh,card_image_of_injective _ (predictArc_injective pred)]
  rfl

end OptimalSorting.Repair
