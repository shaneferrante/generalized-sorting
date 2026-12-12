import GeneralizedSorting.RandomRamBlocks

namespace GeneralizedSorting.RandomRAM

def coinCode {R : ℕ} (r : Fin R) (start continuation : ℕ) : Program (R + 1) :=
  [.flip r.castSucc (start + 1),
   .pure (.branchZero r.castSucc continuation (start + 2)),
   .pure (.action (.zero r.castSucc) (start + 3))] ++
    (RAM.assemble (RAM.compileHeapOp (.pair r r r)) (start + 3) continuation).map Instruction.pure

def Block.codeSize {R : ℕ} : Block R → ℕ
  | .pure code => RAM.codeSize code
  | .coin _ => 7
  | .seq a b => a.codeSize + b.codeSize
  | .branch _ a b => 1 + a.codeSize + b.codeSize
  | .loop _ body => 1 + body.codeSize

def Block.compile {R : ℕ} : Block R → ℕ → ℕ → Program (R + 1)
  | .pure code, start, continuation => (RAM.compile code start continuation).map Instruction.pure
  | .coin r, start, continuation => coinCode r start continuation
  | .seq a b, start, continuation =>
      a.compile start (start + a.codeSize) ++ b.compile (start + a.codeSize) continuation
  | .branch r a b, start, continuation =>
      .pure (.branchZero r.castSucc (start + 1) (start + 1 + a.codeSize)) ::
        (a.compile (start + 1) continuation ++ b.compile (start + 1 + a.codeSize) continuation)
  | .loop r body, start, continuation =>
      .pure (.branchZero r.castSucc continuation (start + 1)) :: body.compile (start + 1) start

theorem Block.compile_length {R : ℕ} (code : Block R) (start continuation : ℕ) :
    (code.compile start continuation).length = code.codeSize := by
  induction code generalizing start continuation with
  | pure code => simp [compile, codeSize, RAM.compile_length]
  | coin r => simp [compile, coinCode, codeSize, RAM.assemble_length, RAM.compileHeapOp]
  | seq a b iha ihb => simp only [compile, codeSize, List.length_append, iha, ihb]
  | branch r a b iha ihb => simp only [compile, codeSize, List.length_cons, List.length_append, iha, ihb]; omega
  | loop r body ih => simp only [compile, codeSize, List.length_cons, ih]; omega

theorem Block.codeSize_pos {R : ℕ} (code : Block R) : 0 < code.codeSize := by
  induction code with
  | pure code => exact RAM.codeSize_pos code
  | coin r => norm_num [codeSize]
  | seq a b iha ihb => dsimp [codeSize]; omega
  | branch r a b iha ihb => dsimp [codeSize]; omega
  | loop r body ih => dsimp [codeSize]; omega

end GeneralizedSorting.RandomRAM
