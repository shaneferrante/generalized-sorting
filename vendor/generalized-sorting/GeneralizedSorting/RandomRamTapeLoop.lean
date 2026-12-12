import GeneralizedSorting.RandomRamTape

namespace GeneralizedSorting.RandomRAM

def tapeBodyStore (s : Machine.Store 4) : Machine.Store 4 :=
  (Machine.Op.right 0 0).apply ((Machine.Op.pair 1 2 1).apply s)

theorem tapeBodyHeap_rep (h : Machine.HeapState 4) (s : Machine.Store 4) (hr : Machine.StoreRep h s) :
    Machine.StoreRep (tapeBodyHeap h) (tapeBodyStore s) :=
  (Machine.Op.right 0 0).heapApply_rep _ _ ((Machine.Op.pair 1 2 1).heapApply_rep _ _ hr)

theorem tapeCoinOp_value (b : Fin 2) (s : Machine.Store 4) (h3 : s 3 = Machine.Data.unary 1) :
    (tapeCoinOp b).apply s 2 = Machine.Data.unary b.val := by
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> simp [tapeCoinOp, Machine.Op.apply, h3, Machine.Data.unary]

theorem bitSegment_succ (tape : ℕ → Fin 2) (offset B : ℕ) :
    bitSegment tape offset (B + 1) = tape offset :: bitSegment tape (offset + 1) B := by
  rw [show B + 1 = 1 + B by omega, bitSegment_add]
  simp [bitSegment]

theorem tape_loop_steps (B : ℕ) (h : Machine.HeapState 4) (s : Machine.Store 4)
    (hr : Machine.StoreRep h s) (ys : List Machine.Data)
    (h0 : s 0 = Machine.Data.unary B) (h1 : s 1 = Machine.Data.list ys)
    (h3 : s 3 = Machine.Data.unary 1) (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out t cost, Steps tapeProgram tape cost (⟨6, RAM.encodeHeap h⟩, offset)
      (⟨15, RAM.encodeHeap out⟩, offset + B) ∧ Machine.StoreRep out t ∧
      t 0 = .nil ∧ t 1 = Machine.Data.list
        (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse ++ ys) ∧
      t 3 = Machine.Data.unary 1 ∧ cost ≤ 9 * B + 1 := by
  induction B generalizing h s ys offset with
  | zero =>
    have hz : h.regs 0 = 0 := (hr 0).zero_iff.mpr h0
    have he0 : (RAM.encodeHeap h).regs 0 = h.regs 0 := by
      change Fin.lastCases (h.heap.length + 1) h.regs ((0 : Fin 4).castSucc) = h.regs 0
      exact Fin.lastCases_castSucc _
    refine ⟨h, s, 1, ?_, hr, h0, ?_, h3, by omega⟩
    · exact Steps.succ (by simp [step, tapeProgram, pureNext, he0, hz]) (Steps.zero _)
    · simpa [bitSegment] using h1
  | succ B ih =>
    have hn : h.regs 0 ≠ 0 := by
      intro hz
      have hh := (hr 0).zero_iff.mp hz
      rw [h0] at hh
      cases hh
    let b := tape offset
    let hc := (tapeCoinOp b).heapApply h
    let sc := (tapeCoinOp b).apply s
    have hrc : Machine.StoreRep hc sc := (tapeCoinOp b).heapApply_rep h s hr
    let hm := tapeBodyHeap hc
    let sm := tapeBodyStore sc
    have hrm : Machine.StoreRep hm sm := tapeBodyHeap_rep hc sc hrc
    have hm0 : sm 0 = Machine.Data.unary B := by
      by_cases hz : b = 0 <;>
        simp [sm, tapeBodyStore, sc, tapeCoinOp, hz, Machine.Op.apply, h0, Machine.Data.unary, Machine.Data.right]
    have hm1 : sm 1 = Machine.Data.list (Machine.Data.unary b.val :: ys) := by
      have hv := tapeCoinOp_value b s h3
      simp only [sm, tapeBodyStore, Machine.Op.apply, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_self]
      rw [show sc 2 = Machine.Data.unary b.val from hv]
      have hsc1 : sc 1 = s 1 := by simp [sc, tapeCoinOp, Machine.Op.apply]; split_ifs <;> rfl
      simp [hsc1, h1, Machine.Data.list]
    have hm3 : sm 3 = Machine.Data.unary 1 := by
      by_cases hz : b = 0 <;> simp [sm, tapeBodyStore, sc, tapeCoinOp, hz, Machine.Op.apply, h3]
    obtain ⟨out, t, ct, ht, hrt, ht0, ht1, ht3, hct⟩ :=
      ih hm sm hrm (Machine.Data.unary b.val :: ys) hm0 hm1 hm3 (offset + 1)
    obtain ⟨cc, hcc, hcstep⟩ := tape_coin_steps h tape offset
    have hb := tape_body_steps hc tape (offset + 1)
    refine ⟨out, t, cc + (5 + ct) + 1, ?_, hrt, ht0, ?_, ht3, by omega⟩
    · have he0 : (RAM.encodeHeap h).regs 0 = h.regs 0 := by
        change Fin.lastCases (h.heap.length + 1) h.regs ((0 : Fin 4).castSucc) = h.regs 0
        exact Fin.lastCases_castSucc _
      have hh := Steps.succ (s := (⟨6, RAM.encodeHeap h⟩, offset)) (t := (⟨7, RAM.encodeHeap h⟩, offset))
        (by simp [step, tapeProgram, pureNext, he0, hn]) (hcstep.trans (hb.trans ht))
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    · simpa only [bitSegment_succ, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, b] using ht1

theorem tape_generate_steps (B : ℕ) (h : Machine.HeapState 4) (s : Machine.Store 4)
    (hr : Machine.StoreRep h s) (h0 : s 0 = Machine.Data.unary B)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out t cost, Steps tapeProgram tape cost (⟨0, RAM.encodeHeap h⟩, offset)
      (⟨15, RAM.encodeHeap out⟩, offset + B) ∧ Machine.StoreRep out t ∧
      t 0 = .nil ∧ t 1 = Machine.Data.list
        (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse) ∧
      cost ≤ 9 * B + 21 := by
  obtain ⟨mid, ci, hi, hri, hci⟩ := tape_init_steps h s hr tape offset
  have hi0 : tapeInitStore s 0 = Machine.Data.unary B := by simp [tapeInitStore, Machine.Op.apply, h0]
  have hi1 : tapeInitStore s 1 = Machine.Data.list [] := by simp [tapeInitStore, Machine.Op.apply, Machine.Data.list]
  have hi3 : tapeInitStore s 3 = Machine.Data.unary 1 := by simp [tapeInitStore, Machine.Op.apply, Machine.Data.unary]
  obtain ⟨out, t, cl, hl, hrt, ht0, ht1, _, hcl⟩ :=
    tape_loop_steps B mid (tapeInitStore s) hri [] hi0 hi1 hi3 tape offset
  exact ⟨out, t, ci + cl, hi.trans hl, hrt, ht0, by simpa using ht1, by omega⟩

theorem tape_generate_run (B : ℕ) (h : Machine.HeapState 4) (s : Machine.Store 4)
    (hr : Machine.StoreRep h s) (h0 : s 0 = Machine.Data.unary B)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out t, run tapeProgram tape (9 * B + 21) (⟨0, RAM.encodeHeap h⟩, offset) =
      (⟨15, RAM.encodeHeap out⟩, offset + B) ∧ Machine.StoreRep out t ∧
      t 1 = Machine.Data.list (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse) := by
  obtain ⟨out, t, cost, hs, hrt, _, ht1, hc⟩ := tape_generate_steps B h s hr h0 tape offset
  refine ⟨out, t, ?_, hrt, ht1⟩
  have hh := run_add_of_halt tapeProgram tape cost (9 * B + 21 - cost) _ _ hs.run
    (tapeProgram_halt _ _ _)
  simpa only [Nat.add_sub_of_le hc] using hh

end GeneralizedSorting.RandomRAM
