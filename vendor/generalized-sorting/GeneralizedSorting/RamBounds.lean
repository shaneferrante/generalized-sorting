import GeneralizedSorting.RamHeap

namespace GeneralizedSorting.RAM

def State.Bounded {R : ℕ} (s : State R) (B : ℕ) : Prop :=
  (∀ i, s.regs i ≤ B) ∧ ∀ bank address, s.memory bank address ≤ B

theorem State.Bounded.mono {R : ℕ} {s : State R} {B C : ℕ} (h : s.Bounded B) (hBC : B ≤ C) :
    s.Bounded C := ⟨fun i => (h.1 i).trans hBC, fun bank a => (h.2 bank a).trans hBC⟩

theorem Op.apply_bounded {R : ℕ} (op : Op R) (s : State R) (B : ℕ) (h : s.Bounded B) :
    (op.apply s).Bounded (B + 1) := by
  constructor
  · intro i
    cases op <;> simp only [apply, Function.update_apply] <;> (try split_ifs) <;>
      first | exact Nat.zero_le _ | exact (h.1 _).trans (Nat.le_succ B) |
        exact Nat.succ_le_succ (h.1 _) | exact (h.2 _ _).trans (Nat.le_succ B)
  · intro bank address
    cases op <;> simp only [apply, Function.update_apply] <;> (try split_ifs) <;>
      (try simp only [Function.update_apply]) <;> (try split_ifs) <;>
      first | exact (h.1 _).trans (Nat.le_succ B) | exact (h.2 _ _).trans (Nat.le_succ B)

theorem step_bounded {R : ℕ} (p : Program R) (s t : Config R) (B : ℕ)
    (h : s.state.Bounded B) (hs : step p s = some t) : t.state.Bounded (B + 1) := by
  unfold step at hs
  cases hp : p[s.pc]? with
  | none => simp [hp] at hs
  | some instruction =>
    rw [hp] at hs
    cases instruction with
    | halt => cases hs
    | action op next => cases hs; exact op.apply_bounded s.state B h
    | jump next => cases hs; exact h.mono (by omega)
    | branchZero r z nz => cases hs; exact h.mono (by omega)

theorem Steps.bounded {R : ℕ} {p : Program R} {n : ℕ} {s t : Config R}
    (hs : Steps p n s t) (B : ℕ) (hb : s.state.Bounded B) : t.state.Bounded (B + n) := by
  induction hs generalizing B with
  | zero => simpa using hb
  | succ hstep hrest ih =>
    have hi := ih (B + 1) (step_bounded _ _ _ B hb hstep)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

theorem run_bounded {R : ℕ} (p : Program R) (fuel : ℕ) (s : Config R) (B : ℕ)
    (h : s.state.Bounded B) : (run p fuel s).state.Bounded (B + fuel) := by
  induction fuel generalizing s B with
  | zero => simpa [run] using h
  | succ fuel ih =>
    cases hs : step p s with
    | none => simp only [run, hs]; exact h.mono (by omega)
    | some t =>
      have hi := ih t (B + 1) (step_bounded p s t B h hs)
      simpa [run, hs, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

theorem heap_fetch_bound (H : Machine.Heap) (hH : H.Bounded) (a : ℕ) :
    (H.fetch a).1 ≤ H.length ∧ (H.fetch a).2 ≤ H.length := by
  by_cases ha : a = 0
  · simp [Machine.Heap.fetch, ha]
  · simp only [Machine.Heap.fetch, if_neg ha]
    cases hp : H[a - 1]? with
    | none => simp
    | some cell => simpa using hH cell (List.mem_of_getElem? hp)

theorem encodeHeap_bounded {R : ℕ} (h : Machine.HeapState R) (s : Machine.Store R)
    (hr : Machine.StoreRep h s) (hH : h.heap.Bounded) :
    (encodeHeap h).Bounded (h.heap.length + 1) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [encodeHeap]
    · simpa only [encodeHeap, Fin.lastCases_castSucc] using (hr.refs_bound j).trans (Nat.le_succ _)
  · intro bank address
    have hh := heap_fetch_bound h.heap hH address
    cases bank
    · exact hh.1.trans (Nat.le_succ _)
    · exact hh.2.trans (Nat.le_succ _)

end GeneralizedSorting.RAM
