import OptimalSorting.SearchQueries
import OptimalSorting.WitnessRisk

namespace OptimalSorting.SearchProgram.Layout
open Finset Model SampleCount
variable {n : ℕ} {G : Graph n} (p : Layout G)

/-- Real-slot membership is public. It distinguishes blanks even if the default
coordinates of a blank coincide with a real incidence. -/
def slot (realSlots : Finset ℕ) (j : ℕ) :=
  if j ∈ realSlots then p.lookup (p.row j) (p.col j) else none

def eligible (h : Hidden G) (realSlots P : Finset ℕ) (negative : ℕ → Bool) : Finset ℕ :=
  P.filter fun j => (match p.slot realSlots j with
    | some (e,a) => (h.answer e != a) && negative (p.col j)
    | none => false : Bool) = true

def draws {α : Type} (realSlots : Finset ℕ) (negative : ℕ → Bool) (finish : Finset ℕ → Program G α) :
    List ℕ → Finset ℕ → Program G α
  | [], I => finish I
  | j :: js, I =>
    match p.slot realSlots j with
    | none => draws realSlots negative finish js I
    | some (e,a) => .ask e fun b =>
      draws realSlots negative finish js (if (b != a) && negative (p.col j) then insert j I else I)

theorem draws_run {α : Type} (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (realSlots P : Finset ℕ)
    (negative : ℕ → Bool) (finish : Finset ℕ → Program G α) (js : List ℕ) (I : Finset ℕ)
    (hj : js.toFinset ⊆ P) :
    let E := p.eligible h realSlots P negative
    let r := run h tape (finish (I ∪ (js.toFinset ∩ E))) i
    let s := run h tape (p.draws realSlots negative finish js I) i
    s.value = r.value ∧ s.bits = r.bits ∧ s.queries ≤ r.queries+js.length := by
  let E := p.eligible h realSlots P negative
  induction js generalizing I with
  | nil => simp [draws]
  | cons j js ih =>
    rw [List.toFinset_cons,insert_subset_iff] at hj
    obtain ⟨hj,ht⟩ := hj
    have hpos (he : j ∈ E) :
        I ∪ ((j::js).toFinset ∩ E) = insert j I ∪ (js.toFinset ∩ E) := by
      ext; simp only [mem_union,mem_inter,List.toFinset_cons,mem_insert]; grind
    have hneg (he : j ∉ E) : I ∪ ((j::js).toFinset ∩ E) = I ∪ (js.toFinset ∩ E) := by
      ext; simp only [mem_union,mem_inter,List.toFinset_cons,mem_insert]; grind
    change _ = (run h tape (finish (I ∪ ((j::js).toFinset ∩ E))) i).value ∧
      _ = (run h tape (finish (I ∪ ((j::js).toFinset ∩ E))) i).bits ∧
      _ ≤ (run h tape (finish (I ∪ ((j::js).toFinset ∩ E))) i).queries+_
    cases hs : p.slot realSlots j with
    | none =>
      have he : j ∉ E := by simp [E,eligible,hs]
      obtain ⟨hv,hb,hq⟩ := ih I ht
      change _ = _ ∧ _ = (run h tape (finish (I ∪ ((j::js).toFinset ∩ E))) i).bits ∧
        _ ≤ (run h tape (finish (I ∪ ((j::js).toFinset ∩ E))) i).queries+_
      rw [hneg he]
      exact ⟨by simpa [draws,hs] using hv,by simpa [draws,hs] using hb,
        by simpa [draws,hs,Nat.add_assoc] using Nat.le_succ_of_le hq⟩
    | some ea =>
      obtain ⟨e,a⟩ := ea
      by_cases hb : ((h.answer e != a) && negative (p.col j)) = true
      · have he : j ∈ E := by simpa [E,eligible,hs,hj] using hb
        obtain ⟨hv,htape,hq⟩ := ih (insert j I) ht
        simpa only [draws,hs,run,if_pos hb,hpos he,List.length_cons,Nat.add_assoc] using
          And.intro hv (And.intro htape (Nat.succ_le_succ hq))
      · have he : j ∉ E := by simpa [E,eligible,hs,hj] using hb
        obtain ⟨hv,htape,hq⟩ := ih I ht
        simpa only [draws,hs,run,if_neg hb,hneg he,List.length_cons,Nat.add_assoc] using
          And.intro hv (And.intro htape (Nat.succ_le_succ hq))

def sampleList {P : Finset ℕ} {N : ℕ} (w : Tape N P) := List.ofFn fun j => (w j).val

theorem sampleList_set {P : Finset ℕ} {N : ℕ} (w : Tape N P) :
    (sampleList w).toFinset = observed P w := by ext; simp [sampleList,observed]

def sampled (realSlots P : Finset ℕ) (negative : ℕ → Bool) (K : ℕ) {N : ℕ} (w : Tape N P) :=
  p.draws realSlots negative (fun I => p.search I K) (sampleList w) ∅

theorem sampled_value (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (realSlots P : Finset ℕ)
    (negative : ℕ → Bool) (K : ℕ) {N : ℕ} (w : Tape N P) :
    let I := observed P w ∩ p.eligible h realSlots P negative
    (run h tape (p.sampled realSlots P negative K w) i).value = (run h tape (p.search I K) i).value := by
  have hP : (sampleList w).toFinset ⊆ P := by
    intro x hx; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx); exact (w j).property
  simpa [sampled,sampleList_set] using
    (p.draws_run h tape i realSlots P negative (fun I => p.search I K) (sampleList w) ∅ hP).1

def reportLoss (E : Finset ℕ) : Option Report → ℕ
  | none => 0
  | some r => E.card - (univ.filter (fun e : E => p.col e.val ∈ r.selected ∨
        p.row e.val ∈ layerQuota p.quotaSize (p.neighbors (p.col e.val)) r.labels)).card

theorem search_loss (h : Hidden G) (tape : ℕ → Bool) (i K : ℕ) (I E : Finset ℕ) :
    p.reportLoss E (run h tape (p.search I K) i).value = loss (p.truth h) E K I := by
  let g := p.truth h
  rw [p.search_value]
  unfold loss
  split
  next hc =>
    simp only [reportLoss,populationCover,Search.Covered]
    congr 2
    ext e
    have he := layerQuota_eq g (g.canonical (g.selected I) I) ∅ (g.neighbors (g.col e.val)) (by simp)
    simp only [mem_filter,mem_univ,true_and]
    apply or_congr_right
    change g.row e.val ∈ layerQuota g.quotaSize (g.neighbors (g.col e.val)) (layers g ∅ (g.canonical (g.selected I) I)) ↔ _
    rw [he]
  next => rfl

/-- Equation (1) for the output of the program that actually probes the padded draws,
the cross edges and the two traversals. The mask is fixed before averaging over draws. -/
theorem sampled_loss_bound (h : Hidden G) (tape : ℕ → Bool) (i : ℕ) (realSlots P : Finset ℕ)
    (hP : P.Nonempty) (negative : ℕ → Bool) (leftRank rightRank : ℕ → ℕ)
    (hbad : ∀ j ∈ p.eligible h realSlots P negative, rightRank (p.col j) < leftRank (p.row j))
    (hgood : ∀ u y, u ∈ (p.truth h).good y → leftRank u < rightRank y)
    (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    let E := p.eligible h realSlots P negative
    let μ := (N:ℝ) * (E.card/(P.card:ℝ))
    average (fun w : Tape N P =>
      (p.reportLoss E (run h tape (p.sampled realSlots P negative K w) i).value : ℝ)) ≤
      28*(P.card/(N:ℝ))*K*(1+Real.log (4+μ/K)) := by
  let E := p.eligible h realSlots P negative
  have hreal (j : ℕ) (hj : j ∈ E) : p.row j ∈ p.neighbors (p.col j) := by
    have hb := (mem_filter.mp hj).2
    cases he : p.slot realSlots j with
    | none => simp [he] at hb
    | some ea =>
      apply (p.present _ _).mp
      unfold slot at he
      split at he
      · simp [he]
      · contradiction
  simp only [p.sampled_value,p.search_loss]
  exact uncovered_eligible_mistakes (p.truth h) P E (filter_subset ..) hP leftRank rightRank
    hbad hgood hreal K N hK hN

end OptimalSorting.SearchProgram.Layout
