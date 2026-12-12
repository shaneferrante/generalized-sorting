import OptimalSorting.PairErrors
import OptimalSorting.OrdinaryOverlap

namespace OptimalSorting.Incidences.Array
open Finset SampleCount Model SearchProgram Layout Independent

variable {n : ℕ} {G : Graph n} (a : Array G)

theorem eligible_filter (h : Hidden G) (R P : Finset ℕ) (hr : R ⊆ a.allSlots)
    (hp : R ⊆ P) (rev : Bool) (q : ℕ) (neg : ℕ → Bool) :
    (a.layout R hr rev q).eligible h R P neg =
      (a.allBad h R hr rev q).filter (fun j => neg (a.code (!rev) j)) := by
  ext j
  simp only [allBad,mem_filter,a.eligible_at,and_true]
  constructor
  · rintro ⟨_,hj,hb,hn⟩; exact ⟨⟨hr hj,hj,hb⟩,hn⟩
  · rintro ⟨⟨_,hj,hb⟩,hn⟩; exact ⟨hp hj,hj,hb,hn⟩

theorem badDegree_mono {U W : Finset ℕ} (hu : U ⊆ W) (c : ℕ → ℕ) (y : ℕ) :
    badDegree U c y ≤ badDegree W c y := card_le_card (filter_subset_filter _ hu)

theorem high_mono {U R V W : Finset ℕ} (hu : U ⊆ R) (hv : V ⊆ W) (s : ℕ) :
    a.highColumns U V s ⊆ a.highColumns R W s := by
  intro y hy
  obtain ⟨hh,hd⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨image_subset_image hu hh,hd.trans (Nat.mul_le_mul_left 2 (badDegree_mono hv _ y))⟩

def positiveFault (W : Finset ℕ) (c : ℕ → ℕ) (s : ℕ) (neg : ℕ → Bool) : Prop :=
  ∃ y ∈ W.image c, neg y = false ∧ 2*badDegree W c y < s

instance (W : Finset ℕ) (c : ℕ → ℕ) (s : ℕ) (neg : ℕ → Bool) : Decidable (positiveFault W c s neg) := by
  unfold positiveFault; infer_instance

def overlapFault (R W : Finset ℕ) (s : ℕ) := ∃ u ∈ a.columns R true, a.crowded R (a.highColumns R W s) u s

instance (R W : Finset ℕ) (s : ℕ) : Decidable (a.overlapFault R W s) := by unfold overlapFault; infer_instance

theorem positive_failure (h : Hidden G) (bits : ℕ → Bool) (i : ℕ) (R : Finset ℕ) (hr : R ⊆ a.allSlots)
    (rev : Bool) (q s k : ℕ) (hw : 0 < a.width) (C : Finset ℕ) (hC : a.columns R rev ⊆ C)
    (d : Tape k (Fin a.width)) :
    let W := a.allBad h R hr rev q
    average (fun w : C → Tape k (Fin a.width) =>
      if positiveFault W (a.code (!rev)) s (negativeMask h (a.columnSlot R hr rev q) s (extend C w d))
      then (1:ℝ) else 0) ≤ (a.columns R rev).card * Real.exp (-(k:ℝ)*(s/(a.width:ℝ))/80) := by
  apply (average_mono _ _ ?_).trans (a.masks_failure h bits i R hr rev q s k hw C hC d)
  intro w
  dsimp only
  split
  next he =>
    obtain ⟨y,hy,hn,hd⟩ := he
    have hyC : y ∈ a.columns R rev := image_subset_image (a.eligible_subset h R _ hr rev q _) hy
    rw [if_pos ⟨y,hyC,Or.inl ⟨hn,hd⟩⟩]
  next => split <;> norm_num

/-- A row cannot contain two mistakes at the same old column. Count its
old-positive mistakes by injecting them into its original high neighbors. -/
theorem row_positive_degree {U R V W : Finset ℕ} (hr : R ⊆ a.allSlots) (hu : U ⊆ R)
    (hv : V ⊆ U) (hw : V ⊆ W) (s u : ℕ) (neg : ℕ → Bool)
    (hpos : ¬positiveFault W (a.code true) s neg) :
    badDegree V (a.code false) u ≤ badDegree (V.filter (fun j => neg (a.code true j))) (a.code false) u +
      (a.neighbors R true u ∩ a.highColumns R W s).card := by
  let F := V.filter (a.code false · = u)
  let B := F.filter fun j => neg (a.code true j) = false
  let A := (V.filter (fun j => neg (a.code true j))).filter (a.code false · = u)
  have hBA : F ⊆ A ∪ B := by
    intro j hj
    obtain ⟨hjV,hju⟩ := mem_filter.mp hj
    cases hn : neg (a.code true j)
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,hn⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hjV,hn⟩,hju⟩)
  have him : B.image (a.code true) ⊆ a.neighbors R true u ∩ a.highColumns R W s := by
    rintro _ hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨hF,hneg⟩ := mem_filter.mp hj
    obtain ⟨hV,hrow⟩ := mem_filter.mp hF
    have hR := hu (hv hV)
    have high : s ≤ 2*badDegree W (a.code true) (a.code true j) :=
      le_of_not_gt (fun hlt => hpos ⟨_,mem_image_of_mem _ (hw hV),hneg,hlt⟩)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨hR,hrow⟩,rfl⟩,mem_filter.mpr ⟨mem_image_of_mem _ hR,high⟩⟩
  have heq : (B.image (a.code true)).card = B.card := by
    apply card_image_of_injOn
    intro j hj l hl hc
    obtain ⟨hjV,hjrow⟩ := mem_filter.mp (mem_filter.mp hj).1
    obtain ⟨hlV,hlrow⟩ := mem_filter.mp (mem_filter.mp hl).1
    exact a.cell_inj (hr (hu (hv hjV))) (hr (hu (hv hlV))) false (hjrow.trans hlrow.symm) hc
  have hnum := card_le_card him
  rw [heq] at hnum
  exact ((card_le_card hBA).trans (card_union_le A B)).trans (Nat.add_le_add_left hnum _)

/-- Deterministic accounting on the actual transposed remainder of a successful
first pass. The cap, screen and mask exceptions are handled separately. -/
theorem pair_charge {R U : Finset ℕ} (h : Hidden G) (hr : R ⊆ a.allSlots) (hu : U ⊆ R)
    (q s : ℕ) (neg₁ neg₂ : ℕ → Bool) (V : Finset ℕ)
    (hs : ¬a.overlapFault R (a.allBad h R hr false q) s)
    (h₁ : ¬positiveFault (a.allBad h R hr false q) (a.code true) s neg₁)
    (h₂ : ¬positiveFault (a.allBad h U (hu.trans hr) true q) (a.code false) s neg₂) :
    let W := a.allBad h R hr false q
    let W' := a.allBad h U (hu.trans hr) true q
    3*(W' ∩ V).card ≤ 3*((W'.filter (fun j => neg₂ (a.code false j))) ∩ V).card +
      4*((W.filter (fun j => neg₁ (a.code true j))) ∩ U).card := by
  let W := a.allBad h R hr false q
  let W' := a.allBad h U (hu.trans hr) true q
  let Z := W'.filter (fun j => neg₁ (a.code true j))
  have he : W' = U ∩ W := a.allBad_restrict h R U hr hu false true q
  have hZ : Z = (W.filter (fun j => neg₁ (a.code true j))) ∩ U := by
    ext j; simp only [Z,he,mem_filter,mem_inter]; tauto
  have hiU : W' ⊆ U := he ▸ inter_subset_left
  have hiW : W' ⊆ W := he ▸ inter_subset_right
  have hh := two_pass_charge W' Z V (a.code false) neg₂ s
    (fun y hy hn => le_of_not_gt (fun hlt => h₂ ⟨y,hy,hn,hlt⟩)) (by
      intro u hu' _
      have huR : u ∈ a.columns R true := image_subset_image (hiU.trans hu) hu'
      have hrow := a.row_positive_degree hr hu hiU hiW s u neg₁ h₁
      have hov : 8*(a.neighbors R true u ∩ a.highColumns R W s).card ≤ s :=
        le_of_not_gt (fun hot => hs ⟨u,huR,hot⟩)
      change badDegree W' (a.code false) u ≤ badDegree Z (a.code false) u + _ at hrow
      omega)
  rwa [hZ] at hh

end OptimalSorting.Incidences.Array
