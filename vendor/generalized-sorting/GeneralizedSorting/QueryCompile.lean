import GeneralizedSorting.QueryBlocks
import GeneralizedSorting.RandomCompileExec

namespace GeneralizedSorting.QueryRAM

def Block.codeSize {R : ℕ} : Block R → ℕ
  | .base code => code.codeSize
  | .ask _ _ _ => 20
  | .seq a b => a.codeSize + b.codeSize
  | .branch _ a b => 1 + a.codeSize + b.codeSize
  | .loop _ body => 1 + body.codeSize

def Block.compile {R : ℕ} (c x y : Fin R) : Block R → ℕ → ℕ → Program (R + 1)
  | .base code, start, continuation => (code.compile start continuation).map Instruction.base
  | .ask u v r, start, continuation => sourceQueryCode u v r c x y start continuation
  | .seq a b, start, continuation =>
      a.compile c x y start (start + a.codeSize) ++ b.compile c x y (start + a.codeSize) continuation
  | .branch r a b, start, continuation =>
      .base (.pure (.branchZero r.castSucc (start + 1) (start + 1 + a.codeSize))) ::
        (a.compile c x y (start + 1) continuation ++ b.compile c x y (start + 1 + a.codeSize) continuation)
  | .loop r body, start, continuation =>
      .base (.pure (.branchZero r.castSucc continuation (start + 1))) :: body.compile c x y (start + 1) start

theorem Block.compile_length {R : ℕ} (code : Block R) (c x y : Fin R) (start continuation : ℕ) :
    (code.compile c x y start continuation).length = code.codeSize := by
  induction code generalizing start continuation with
  | base code => simp [compile, codeSize, RandomRAM.Block.compile_length]
  | ask u v r => simp [compile, codeSize, sourceQueryCode_length]
  | seq a b iha ihb => simp only [compile, codeSize, List.length_append, iha, ihb]
  | branch r a b iha ihb => simp only [compile, codeSize, List.length_cons, List.length_append, iha, ihb]; omega
  | loop r body ih => simp only [compile, codeSize, List.length_cons, ih]; omega

theorem Block.codeSize_pos {R : ℕ} (code : Block R) : 0 < code.codeSize := by
  induction code with
  | base code => exact RandomRAM.Block.codeSize_pos code
  | ask u v r => norm_num [codeSize]
  | seq a b iha ihb => dsimp [codeSize]; omega
  | branch r a b iha ihb => dsimp [codeSize]; omega
  | loop r body ih => dsimp [codeSize]; omega

end GeneralizedSorting.QueryRAM
