import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! Public queries, fixed hidden inputs, finite fair tapes, and the exact all-edge fallback. -/
namespace OptimalSorting
namespace Model

abbrev Vertex (n : ℕ) := Fin n
abbrev Arc (n : ℕ) := Vertex n × Vertex n

structure Graph (n : ℕ) where
  edges : List (Arc n)
  nodup : edges.Nodup
  canonical : ∀ e ∈ edges, e.1 < e.2

def Graph.Adj {n} (G : Graph n) (u v : Vertex n) : Prop :=
  (u,v) ∈ G.edges ∨ (v,u) ∈ G.edges

abbrev Edge {n} (G : Graph n) := {e // e ∈ G.edges}

/-- A hidden list, with rank labels witnessing its strict order. -/
structure Hidden {n} (G : Graph n) where
  order : List (Vertex n)
  rank : Vertex n → ℕ
  complete : order.toFinset = Finset.univ
  increasing : order.Pairwise fun u v => rank u < rank v
  path : order.IsChain G.Adj

def Hidden.answer {n} {G : Graph n} (h : Hidden G) (e : Edge G) : Bool :=
  decide (h.rank e.val.1 < h.rank e.val.2)

/-- The program may branch only on public computations, legal answers and fair bits. -/
inductive Program {n : ℕ} (G : Graph n) (α : Type) where
  | done (value : α)
  | ask (edge : Edge G) (next : Bool → Program G α)
  | coin (next : Bool → Program G α)

structure Run (α : Type) where
  value : α
  queries : ℕ
  bits : ℕ

def run {n α} {G : Graph n} (h : Hidden G) (tape : ℕ → Bool) :
    Program G α → ℕ → Run α
  | .done v, _ => ⟨v,0,0⟩
  | .ask e next, i =>
    let r := run h tape (next (h.answer e)) i
    ⟨r.value, r.queries+1, r.bits⟩
  | .coin next, i =>
    let r := run h tape (next (tape i)) (i+1)
    ⟨r.value, r.queries, r.bits+1⟩

def oriented {n} (e : Arc n) (forward : Bool) : Arc n :=
  if forward then e else (e.2,e.1)

def queryList {n α} {G : Graph n} (es : List (Edge G)) (arcs : Finset (Arc n))
    (finish : Finset (Arc n) → α) : Program G α :=
  match es with
  | [] => .done (finish arcs)
  | e::tail => .ask e fun a => queryList tail (insert (oriented e.val a) arcs) finish

def trueArcs {n} {G : Graph n} (h : Hidden G) (es : List (Edge G)) : Finset (Arc n) :=
  (es.map fun e => oriented e.val (h.answer e)).toFinset

theorem run_queryList {n α} {G : Graph n} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ)
    (es : List (Edge G)) (arcs : Finset (Arc n)) (f : Finset (Arc n) → α) :
    run h tape (queryList es arcs f) i = ⟨f (arcs ∪ trueArcs h es), es.length, 0⟩ := by
  induction es generalizing arcs with
  | nil => simp [queryList, trueArcs, run]
  | cons e es ih =>
    simp [queryList, run, ih, trueArcs, Finset.insert_union, Finset.union_insert]

def sources {n} (A : Finset (Arc n)) (R : Finset (Vertex n)) :=
  R.filter fun v => ∀ u ∈ R, (u,v) ∉ A

def topSort {n} (A : Finset (Arc n)) (R : Finset (Vertex n)) : ℕ → List (Vertex n)
  | 0 => []
  | k+1 =>
    if h : (sources A R).Nonempty then
      let v := (sources A R).min' h
      v :: topSort A (R.erase v) k
    else []

theorem predecessor {n} (A : Finset (Arc n)) (x : Vertex n) (xs : List (Vertex n))
    (hc : (x::xs).IsChain fun u v => (u,v) ∈ A) :
    ∀ z ∈ xs, ∃ u ∈ x::xs, (u,z) ∈ A := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hxy, ht⟩ := List.isChain_cons_cons.mp hc
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, by simp, hxy⟩
    · obtain ⟨u,hu,ha⟩ := ih y ht z hz
      exact ⟨u,List.mem_cons_of_mem _ hu,ha⟩

theorem topSort_correct {n} (A : Finset (Arc n)) (rank : Vertex n → ℕ)
    (ha : ∀ e ∈ A, rank e.1 < rank e.2) (xs : List (Vertex n))
    (hi : xs.Pairwise fun u v => rank u < rank v)
    (hc : xs.IsChain fun u v => (u,v) ∈ A) :
    topSort A xs.toFinset xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.pairwise_cons.mp hi
    have hnot : y ∉ ys := fun hh => (Nat.lt_irrefl _) (hy y hh)
    have hs : sources A (y::ys).toFinset = {y} := by
      ext z
      simp only [sources, Finset.mem_filter, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · rintro ⟨hz,hno⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · rfl
        · obtain ⟨u,hu,ha'⟩ := predecessor A y ys hc z hz
          exact (hno u hu ha').elim
      · rintro rfl
        refine ⟨by simp, fun u hu he => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact (Nat.lt_irrefl _) (ha _ he)
        · exact (hy u hu).asymm (ha _ he)
    have hsrc : (sources A (y::ys).toFinset).Nonempty := hs ▸ Finset.singleton_nonempty y
    have hmin : (sources A (y::ys).toFinset).min' hsrc = y := by
      have hh := Finset.min'_mem _ hsrc
      exact Finset.mem_singleton.mp (hs ▸ hh : (sources A (y::ys).toFinset).min' hsrc ∈ {y})
    simp only [List.length_cons, topSort, dif_pos hsrc, hmin]
    rw [List.toFinset_cons, Finset.erase_insert (by simpa using hnot), ih ht hc.tail]

def fallback {n} (G : Graph n) : Program G (List (Vertex n)) :=
  queryList G.edges.attach ∅ fun A => topSort A Finset.univ n

theorem oriented_rank_lt {n} {G : Graph n} (h : Hidden G) (e : Edge G) :
    let a := oriented e.val (h.answer e)
    h.rank a.1 < h.rank a.2 := by
  have hne (v u : Vertex n) (he : (v,u) ∈ G.edges) : h.rank v ≠ h.rank u := by
    have hnd := G.canonical _ he
    have hmem (z : Vertex n) : z ∈ h.order := by
      apply List.mem_toFinset.mp; rw [h.complete]; simp
    have relation : ∀ ⦃a⦄, a ∈ h.order → ∀ ⦃b⦄, b ∈ h.order → a = b ∨ h.rank a ≠ h.rank b := by
      apply List.Pairwise.forall_of_forall_of_flip (R := fun a b => a = b ∨ h.rank a ≠ h.rank b) (fun x _ => Or.inl rfl)
      · exact h.increasing.imp (fun hh => Or.inr hh.ne)
      · exact h.increasing.imp (fun hh => Or.inr hh.ne')
    exact (relation (hmem v) (hmem u)).resolve_left hnd.ne
  rcases e with ⟨⟨v,u⟩, hz⟩
  by_cases hh : h.rank v < h.rank u
  · simp [oriented, Hidden.answer, hh]
  · simpa [oriented, Hidden.answer, hh] using (lt_of_le_of_ne (Nat.le_of_not_gt hh) (hne _ _ hz).symm)

theorem trueArcs_valid {n} {G : Graph n} (h : Hidden G) (es : List (Edge G)) :
    ∀ e ∈ trueArcs h es, h.rank e.1 < h.rank e.2 := by
  intro e he
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact oriented_rank_lt h z

theorem fallback_exact {n} (G : Graph n) (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) :
    run h tape (fallback G) i = ⟨h.order,G.edges.length,0⟩ := by
  let A := trueArcs h G.edges.attach
  have hA := trueArcs_valid h G.edges.attach
  have hdir (u v : Vertex n) (hadj : G.Adj u v) (huv : h.rank u < h.rank v) :
      (u,v) ∈ A := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    rcases hadj with he | he
    · exact ⟨⟨(u,v),he⟩, by simp, by simp [oriented, Hidden.answer, huv]⟩
    · exact ⟨⟨(v,u),he⟩, by simp, by simp [oriented, Hidden.answer, huv.asymm]⟩
  have hc : h.order.IsChain fun u v => (u,v) ∈ A := List.isChain_iff_getElem.mpr
    (fun j hj => hdir _ _ (h.path.getElem j hj) (h.increasing.isChain.getElem j hj))
  have ht := topSort_correct A h.rank hA h.order h.increasing hc
  have hnodup : h.order.Nodup := h.increasing.imp (fun {a b} hab he => (by subst b; exact (Nat.lt_irrefl _) hab))
  have hn : h.order.length = n := by
    rw [← List.toFinset_card_of_nodup hnodup, h.complete]; simp
  rw [h.complete, hn] at ht
  simpa [fallback, run_queryList, A] using congrArg (fun x => Run.mk x G.edges.length 0) ht

end Model
end OptimalSorting
