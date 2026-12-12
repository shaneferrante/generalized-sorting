import GeneralizedSorting.RandomCompiledRun
import GeneralizedSorting.BitTapeReverse

namespace GeneralizedSorting.RandomRAM

/-- These blocks use the sampler's scratch registers: count0, temporary bit1,
and output24. All public sampler inputs remain outside their write set. -/
def generateTapeBody : Block 26 := .seq (.coin 1)
  (.pure (.seq (.op (.pair 24 1 24)) (.op (.right 0 0))))
def generateTapeLoop : Block 26 := .loop 0 generateTapeBody
def generateTapeBlock : Block 26 := .seq (.pure (.op (.clear 24))) generateTapeLoop

def generateTapeBodyStore (s : Machine.Store 26) (b : Fin 2) : Machine.Store 26 :=
  (Machine.Op.right 0 0).apply ((Machine.Op.pair 24 1 24).apply
    (Function.update s 1 (Machine.Data.unary b.val)))

theorem generateTapeBody_exec (s : Machine.Store 26) (tape : ℕ → Fin 2) (offset : ℕ) :
    BlockExec tape generateTapeBody s offset (generateTapeBodyStore s (tape offset)) (offset + 1) 5 :=
  BlockExec.seq (BlockExec.coin _ _ _) (BlockExec.pure (Machine.Exec.seq (Machine.Exec.op _ _) (Machine.Exec.op _ _)) _)

theorem generateTapeLoop_exec (B : ℕ) (s : Machine.Store 26) (ys : List Machine.Data)
    (h0 : s 0 = Machine.Data.unary B) (h24 : s 24 = Machine.Data.list ys)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out, BlockExec tape generateTapeLoop s offset out (offset + B) (6 * B + 1) ∧
      out 0 = .nil ∧ out 24 = Machine.Data.list
        (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse ++ ys) := by
  induction B generalizing s ys offset with
  | zero => exact ⟨s, BlockExec.loop_nil h0, h0, by simpa [bitSegment] using h24⟩
  | succ B ih =>
    let mid := generateTapeBodyStore s (tape offset)
    have hm0 : mid 0 = Machine.Data.unary B := by
      simp [mid, generateTapeBodyStore, Machine.Op.apply, h0, Machine.Data.unary, Machine.Data.right]
    have hm24 : mid 24 = Machine.Data.list (Machine.Data.unary (tape offset).val :: ys) := by
      simp [mid, generateTapeBodyStore, Machine.Op.apply, h24, Machine.Data.list]
    obtain ⟨out, he, ho0, ho24⟩ := ih mid (Machine.Data.unary (tape offset).val :: ys) hm0 hm24 (offset + 1)
    refine ⟨out, ?_, ho0, ?_⟩
    · have hh := BlockExec.loop_pair (r := (0 : Fin 26)) h0 (generateTapeBody_exec s tape offset) he
      convert hh using 1 <;> omega
    · simpa only [bitSegment_succ, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using ho24

theorem generateTapeBlock_exec (B : ℕ) (s : Machine.Store 26) (h0 : s 0 = Machine.Data.unary B)
    (tape : ℕ → Fin 2) (offset : ℕ) :
    ∃ out, BlockExec tape generateTapeBlock s offset out (offset + B) (6 * B + 3) ∧
      out 24 = Machine.Data.list (((bitSegment tape offset B).map (fun b => Machine.Data.unary b.val)).reverse) := by
  let mid := (Machine.Op.clear (24 : Fin 26)).apply s
  obtain ⟨out, he, _, ho24⟩ := generateTapeLoop_exec B mid []
    (by simpa [mid, Machine.Op.apply] using h0) (by simp [mid, Machine.Op.apply, Machine.Data.list]) tape offset
  refine ⟨out, ?_, by simpa using ho24⟩
  have hh := BlockExec.seq (BlockExec.pure (Machine.Exec.op (.clear 24) s) offset) he
  convert hh using 1
  omega

def reversedPrefix (tape : ℕ → Fin 2) (offset B : ℕ) : ℕ → Fin 2 :=
  tapeOfDigits (reverseDigits B (fun i => tape (offset + i.val)))

theorem reversedPrefix_segment (tape : ℕ → Fin 2) (offset B : ℕ) :
    bitSegment (reversedPrefix tape offset B) 0 B = (bitSegment tape offset B).reverse := by
  rw [reversedPrefix, bitSegment_digits, ofFn_reverseDigits, bitSegment_ofFn]

theorem reversedPrefix_digits {B : ℕ} (digits : Fin B → Fin 2) :
    reversedPrefix (tapeOfDigits digits) 0 B = tapeOfDigits (reverseDigits B digits) := by
  unfold reversedPrefix
  congr 2
  funext i
  simpa using tapeOfDigits_at digits i

end GeneralizedSorting.RandomRAM
