import GeneralizedSorting.RamArrayState
import GeneralizedSorting.RamCompiledRun

namespace GeneralizedSorting.RAM

structure ArrayWordConfig (R w : ℕ) where
  pc : Word w
  state : WordArrays R w

def ArrayWordConfig.decode {R w : ℕ} (s : ArrayWordConfig R w) : WordConfig R w := ⟨s.pc, s.state.decode⟩
def ArrayWordConfig.ofWords {R w : ℕ} (s : WordConfig R w) : ArrayWordConfig R w := ⟨s.pc, WordArrays.ofWords s.state⟩

theorem ArrayWordConfig.decode_ofWords {R w : ℕ} (s : WordConfig R w) : (ofWords s).decode = s := by
  simp [decode, ofWords, WordArrays.decode_ofWords]

def arrayWordStep {R w : ℕ} (p : WordProgram R w) (s : ArrayWordConfig R w) : Option (ArrayWordConfig R w) :=
  match p[s.pc.val]? with
  | none | some .halt => none
  | some (.action op next) => some ⟨next, op.arrayWordApply s.state⟩
  | some (.jump next) => some ⟨next, s.state⟩
  | some (.branchZero r z nz) => some ⟨if s.state.regs[r.val].val = 0 then z else nz, s.state⟩

def arrayWordRun {R w : ℕ} (p : WordProgram R w) : ℕ → ArrayWordConfig R w → ArrayWordConfig R w
  | 0, s => s
  | fuel + 1, s => match arrayWordStep p s with
      | none => s
      | some t => arrayWordRun p fuel t

theorem arrayWordStep_decode {R w : ℕ} (p : WordProgram R w) (s : ArrayWordConfig R w) :
    (arrayWordStep p s).map ArrayWordConfig.decode = wordStep p s.decode := by
  unfold arrayWordStep wordStep
  simp only [ArrayWordConfig.decode]
  cases h : p[s.pc.val]? with
  | none => rfl
  | some instruction =>
    cases instruction <;>
      simp [ArrayWordConfig.decode, Op.arrayWordApply_decode]
    rfl

theorem arrayWordRun_decode {R w : ℕ} (p : WordProgram R w) (fuel : ℕ) (s : ArrayWordConfig R w) :
    (arrayWordRun p fuel s).decode = wordRun p fuel s.decode := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have hh := arrayWordStep_decode p s
    cases h : arrayWordStep p s with
    | none =>
      have hn : wordStep p s.decode = none := by simpa [h] using hh.symm
      simp [arrayWordRun, h, wordRun, hn]
    | some t =>
      have ht : wordStep p s.decode = some t.decode := by simpa [h] using hh.symm
      simpa [arrayWordRun, h, wordRun, ht] using ih t

/-- Array initialization is explicit tabulation; its time is not folded into
this execution refinement or the source-to-RAM instruction budget. -/
def arrayCompiledRun {R : ℕ} (code : Machine.Code R) (h : Machine.HeapState R) (budget : ℕ) :
    ArrayWordConfig (R + 1) (wordWidth (compilationBound code h budget)) :=
  let w := wordWidth (compilationBound code h budget)
  arrayWordRun (compiledWordProgram code w) (4 * budget) (ArrayWordConfig.ofWords (compiledWordInitial w h))

theorem arrayCompiledRun_decode {R : ℕ} (code : Machine.Code R) (h : Machine.HeapState R) (budget : ℕ) :
    (arrayCompiledRun code h budget).decode =
      wordRun (compiledWordProgram code (wordWidth (compilationBound code h budget))) (4 * budget)
        (compiledWordInitial (wordWidth (compilationBound code h budget)) h) := by
  simp [arrayCompiledRun, arrayWordRun_decode, ArrayWordConfig.decode_ofWords]

end GeneralizedSorting.RAM
