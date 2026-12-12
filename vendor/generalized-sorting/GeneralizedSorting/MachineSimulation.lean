import GeneralizedSorting.MachineHeap

namespace GeneralizedSorting.Machine

theorem heapStep_simulation {R : ℕ} (h : HeapConfig R) (s : Config R) (hr : ConfigRep h s) :
    match step s with
    | none => heapStep h = none
    | some t => ∃ u, heapStep h = some u ∧ ConfigRep u t := by
  rcases h with ⟨hc, hh⟩
  rcases s with ⟨sc, ss⟩
  rcases hr with ⟨he, hr⟩
  dsimp only at he hr
  subst hc
  cases sc with
  | nil => rfl
  | cons code rest =>
    cases code with
    | skip => exact ⟨_, rfl, rfl, hr⟩
    | op op => exact ⟨_, rfl, rfl, op.heapApply_rep hh ss hr⟩
    | seq a b => exact ⟨_, rfl, rfl, hr⟩
    | branch r a b =>
      cases hs : ss r with
      | nil =>
        have hz := (hr r).zero_iff.mpr hs
        simp only [step, hs, heapStep, hz, if_true]
        exact ⟨_, rfl, rfl, hr⟩
      | pair x y =>
        have hz : hh.regs r ≠ 0 := by
          intro hz
          have hn := (hr r).zero_iff.mp hz
          simp [hs] at hn
        simp only [step, hs, heapStep, if_neg hz]
        exact ⟨_, rfl, rfl, hr⟩
    | loop r body =>
      cases hs : ss r with
      | nil =>
        have hz := (hr r).zero_iff.mpr hs
        simp only [step, hs, heapStep, hz, if_true]
        exact ⟨_, rfl, rfl, hr⟩
      | pair x y =>
        have hz : hh.regs r ≠ 0 := by
          intro hz
          have hn := (hr r).zero_iff.mp hz
          simp [hs] at hn
        simp only [step, hs, heapStep, if_neg hz]
        exact ⟨_, rfl, rfl, hr⟩

theorem heapRun_simulation {R : ℕ} (fuel : ℕ) (h : HeapConfig R) (s : Config R)
    (hr : ConfigRep h s) : ConfigRep (heapRun fuel h) (run fuel s) := by
  induction fuel generalizing h s with
  | zero => exact hr
  | succ fuel ih =>
    have hh := heapStep_simulation h s hr
    cases hs : step s with
    | none =>
      rw [hs] at hh
      simpa [run, heapRun, hs, hh] using hr
    | some t =>
      rw [hs] at hh
      obtain ⟨u, hu, hr⟩ := hh
      simpa [run, heapRun, hs, hu] using ih u t hr

theorem heapStep_growth {R : ℕ} (s t : HeapConfig R) (h : heapStep s = some t) :
    t.state.heap.length ≤ s.state.heap.length + 1 := by
  rcases s with ⟨pending, state⟩
  cases pending with
  | nil => simp [heapStep] at h
  | cons code rest =>
    cases code with
    | skip => cases h; simp
    | op op => cases h; exact (op.heapApply_growth state).2
    | seq a b => cases h; simp
    | branch r a b =>
      simp only [heapStep] at h
      split at h <;> cases h <;> simp
    | loop r body =>
      simp only [heapStep] at h
      split at h <;> cases h <;> simp

theorem heapRun_growth {R : ℕ} (fuel : ℕ) (s : HeapConfig R) :
    (heapRun fuel s).state.heap.length ≤ s.state.heap.length + fuel := by
  induction fuel generalizing s with
  | zero => simp [heapRun]
  | succ fuel ih =>
    cases hs : heapStep s with
    | none => simp only [heapRun, hs]; omega
    | some t =>
      have hg := heapStep_growth s t hs
      have hi := ih t
      simp only [heapRun, hs]
      omega

theorem Exec.heapRun {R : ℕ} {code : Code R} {s t : Store R} {cost : ℕ}
    (he : Exec code s t cost) (h : HeapState R) (hr : StoreRep h s) :
    (heapRun cost ⟨[code], h⟩).pending = [] ∧
      StoreRep (heapRun cost ⟨[code], h⟩).state t ∧
      (heapRun cost ⟨[code], h⟩).state.heap.length ≤ h.heap.length + cost := by
  have hh := heapRun_simulation cost ⟨[code], h⟩ ⟨[code], s⟩ ⟨rfl, hr⟩
  rw [he.run] at hh
  exact ⟨hh.1, hh.2, heapRun_growth cost _⟩

end GeneralizedSorting.Machine
