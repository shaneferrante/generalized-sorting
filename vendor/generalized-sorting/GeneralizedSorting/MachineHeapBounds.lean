import GeneralizedSorting.MachinePacking

namespace GeneralizedSorting.Machine

/-- Every address stored in a cell is an existing cell or nil. -/
def Heap.Bounded (H : Heap) : Prop := ∀ p ∈ H, p.1 ≤ H.length ∧ p.2 ≤ H.length

theorem Heap.bounded_append_cell {H : Heap} (hH : H.Bounded) (l r : ℕ)
    (hl : l ≤ H.length) (hr : r ≤ H.length) : (H ++ [(l, r)]).Bounded := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  simp only [List.length_append, List.length_singleton]
  rcases hp with hp | rfl
  · obtain ⟨h1, h2⟩ := hH p hp
    exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem pack_bounded (H : Heap) (a : Data) (hH : H.Bounded) : (pack H a).1.Bounded := by
  induction a generalizing H with
  | nil => exact hH
  | pair a b iha ihb =>
    have hb := ihb (pack H a).1 (iha H hH)
    have ha := (pack_spec H a).2.2.ref_le
    have hlen := List.IsPrefix.length_le (pack_spec (pack H a).1 b).1
    have hr := (pack_spec (pack H a).1 b).2.2.ref_le
    exact Heap.bounded_append_cell hb _ _ (ha.trans hlen) hr

theorem Op.heapApply_bounded {R : ℕ} (op : Op R) (h : HeapState R) (s : Store R)
    (hH : h.heap.Bounded) (hr : StoreRep h s) : (op.heapApply h).heap.Bounded := by
  cases op with
  | pair d a b => exact Heap.bounded_append_cell hH _ _ (hr.refs_bound a) (hr.refs_bound b)
  | _ => exact hH

theorem heapStep_bounded {R : ℕ} (h t : HeapConfig R) (s : Config R)
    (hr : ConfigRep h s) (hH : h.state.heap.Bounded) (ht : heapStep h = some t) : t.state.heap.Bounded := by
  rcases h with ⟨pending, state⟩
  cases pending with
  | nil => simp [heapStep] at ht
  | cons code rest =>
    cases code with
    | skip => cases ht; exact hH
    | op op => cases ht; exact op.heapApply_bounded state s.store hH hr.2
    | seq a b => cases ht; exact hH
    | branch r a b => simp only [heapStep] at ht; split at ht <;> cases ht <;> exact hH
    | loop r body => simp only [heapStep] at ht; split at ht <;> cases ht <;> exact hH

theorem heapRun_bounded {R : ℕ} (fuel : ℕ) (h : HeapConfig R) (s : Config R)
    (hr : ConfigRep h s) (hH : h.state.heap.Bounded) : (heapRun fuel h).state.heap.Bounded := by
  induction fuel generalizing h s with
  | zero => exact hH
  | succ fuel ih =>
    have hh := heapStep_simulation h s hr
    cases hs : step s with
    | none =>
      rw [hs] at hh
      simpa [heapRun, hh] using hH
    | some t =>
      rw [hs] at hh
      obtain ⟨u, hu, hru⟩ := hh
      have hb := heapStep_bounded h u s hr hH hu
      simpa [heapRun, hu] using ih u t hru hb

theorem heapRun_register_bound {R : ℕ} (fuel : ℕ) (h : HeapConfig R) (s : Config R)
    (hr : ConfigRep h s) (i : Fin R) :
    (heapRun fuel h).state.regs i ≤ h.state.heap.length + fuel :=
  (heapRun_simulation fuel h s hr).2.refs_bound i |>.trans (heapRun_growth fuel h)

theorem heapStep_pending_bound {R : ℕ} (s t : HeapConfig R) (h : heapStep s = some t) :
    t.pending.length ≤ s.pending.length + 1 := by
  rcases s with ⟨pending, state⟩
  cases pending with
  | nil => simp [heapStep] at h
  | cons code rest =>
    cases code with
    | skip => cases h; simp only [List.length_cons]; omega
    | op op => cases h; simp only [List.length_cons]; omega
    | seq a b => cases h; simp
    | branch r a b => simp only [heapStep] at h; split at h <;> cases h <;> simp
    | loop r body => simp only [heapStep] at h; split at h <;> cases h <;> simp only [List.length_cons] <;> omega

theorem heapRun_pending_bound {R : ℕ} (fuel : ℕ) (s : HeapConfig R) :
    (heapRun fuel s).pending.length ≤ s.pending.length + fuel := by
  induction fuel generalizing s with
  | zero => simp [heapRun]
  | succ fuel ih =>
    cases hs : heapStep s with
    | none => simp only [heapRun, hs]; omega
    | some t =>
      have hh := heapStep_pending_bound s t hs
      have hi := ih t
      simp only [heapRun, hs]
      omega

theorem lookupHeapInitial_bounded (k : ℕ) (xs : List Data) : (lookupHeapInitial k xs).heap.Bounded := by
  exact pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))

end GeneralizedSorting.Machine
