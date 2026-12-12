import GeneralizedSorting.RandomTapeBlock
import GeneralizedSorting.MachineTrial
import GeneralizedSorting.MachineWrite
import OptimalSorting.DrawWork

/-! The finite-choice compiler's rejection sampler on a stream of fresh coins.
The block returns at the first success, with the same tape cursor as the abstract draw. -/
namespace OptimalSorting.UniformDrawMachine
open GeneralizedSorting GeneralizedSorting.Machine GeneralizedSorting.RandomRAM

def small {k : ℕ} (hk : k ≤ 26) : Fin k → Fin 26 := Fin.castLE hk
theorem small_inj {k : ℕ} (hk : k ≤ 26) : Function.Injective (small hk) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin 26 => i.val) h)

def reverseRegs : Fin 5 → Fin 26 := ![0,8,1,24,9]
theorem reverse_inj : Function.Injective reverseRegs := by decide

def bitCountCode : Code 26 := .seq (clogCode.rename (small (by decide))) (.op (.copy 0 4))
def evaluateCode : Code 26 := .seq (.op (.clear 8)) (.seq (restoreLoop.rename reverseRegs)
  (trialCode.rename (small (by decide))))
def trial : Block 26 := .seq (.pure bitCountCode) (.seq generateTapeBlock (.pure evaluateCode))

def trialBound (m : ℕ) := 44*m^2+87*m+90

theorem trial_exec (m : ℕ) (s : Store 26) (h7 : s 7 = Data.unary m) (tape : ℕ → Fin 2) (i : ℕ) :
    let run := (trialProgram m).run tape i
    ∃ t c, BlockExec tape trial s i t run.2 c ∧ c ≤ trialBound m ∧
      t 10 = Data.optionUnary (run.1.map Fin.val) := by
  obtain ⟨u,c,hu,hc,_,hu4⟩ := clogCode_exec m (s ∘ small (by decide)) h7
  obtain ⟨a,ha,hr⟩ := hu.rename _ (small_inj _) s rfl
  let b := (Op.copy (0 : Fin 26) 4).apply a
  have hb : Exec bitCountCode s b (1+c+1) := Exec.seq ha (Exec.op _ _)
  have hb0 : b 0 = Data.unary (rejectionBits m) :=
    (show b 0 = a 4 by simp [b,Op.apply]).trans ((congrFun hr 4).trans hu4)
  obtain ⟨d,hd,hd24⟩ := generateTapeBlock_exec _ b hb0 tape i
  let f := (Op.clear (8 : Fin 26)).apply d
  have hf : Exec (.op (.clear 8)) d f 1 := Exec.op _ _
  let digits := fun j : Fin (rejectionBits m) => tape (i+j.val)
  let raw := (List.ofFn digits).map fun x => Data.unary x.val
  obtain ⟨z,hz,_,hz1,_,_⟩ := restoreLoop_exec raw.reverse [] (f ∘ reverseRegs)
    (by simpa [raw,digits,reverseRegs,f,Op.apply,bitSegment_ofFn] using hd24)
    (by simp [reverseRegs,f,Op.apply,Data.list])
  obtain ⟨g,hg,hrep⟩ := hz.rename _ reverse_inj f rfl
  have hg8 : g 8 = Data.list raw := by simpa using (congrFun hrep 1).trans hz1
  have hg7 := (hg.frame 7 (by decide)).trans ((hf.frame 7 (by decide)).trans
    ((hd.frame 7 (by decide)).trans ((hb.frame 7 (by decide)).trans h7)))
  obtain ⟨y,k,hy,hk,hy10,_⟩ := trialCode_exec m digits [] (g ∘ small (by decide)) hg7
    (by simpa [raw,small] using hg8)
  obtain ⟨t,ht,hval⟩ := hy.rename _ (small_inj _) g rfl
  simp only [trialProgram_run]
  refine ⟨t,_,BlockExec.seq (.pure hb i) (BlockExec.seq hd (.pure (Exec.seq hf (Exec.seq hg ht)) _)),
    ?_,(congrFun hval 10).trans hy10⟩
  simp only [List.length_reverse,raw,List.length_map,List.length_ofFn]
  have hh := rejectionBits_le m
  unfold trialBound; unfold trialBudget at hk
  omega

def retryBody : Block 26 := .seq trial (.branch 10 (.pure (.op (.right 12 12))) (.pure (.op (.clear 12))))
def retryLoop : Block 26 := .loop 12 retryBody

theorem loop_exec (m t : ℕ) (s : Store 26) (h7 : s 7 = Data.unary m)
    (h12 : s 12 = Data.unary t) (h10 : s 10 = .nil) (tape : ℕ → Fin 2) (i : ℕ) :
    let r := retryTape m t tape i
    ∃ out c, BlockExec tape retryLoop s i out r.2 c ∧ c ≤ t*(trialBound m+4)+1 ∧
      out 10 = Data.optionUnary (r.1.map Fin.val) := by
  induction t generalizing i s with
  | zero => exact ⟨s,1,BlockExec.loop_nil h12,by simp,h10⟩
  | succ t ih =>
    obtain ⟨a,c,ha,hc,ha10⟩ := trial_exec m s h7 tape i
    simp only [trialProgram_run] at ha ha10
    have ha12 := (ha.frame 12 (by decide)).trans h12
    cases hv : acceptBelow m (binaryValue (fun j : Fin (rejectionBits m) => tape (i+j.val))) with
    | none =>
      let b := (Op.right (12 : Fin 26) 12).apply a
      have hb : BlockExec tape retryBody s i b (i+rejectionBits m) (1+c+2) :=
        BlockExec.seq ha (BlockExec.branch_nil (by simpa [hv,Data.optionUnary] using ha10) (.pure (Exec.op _ _) _))
      have hb10 : b 10 = .nil := by simpa [b,Op.apply,hv,Data.optionUnary] using ha10
      obtain ⟨out,k,ho,hk,hov⟩ := ih b ((hb.frame 7 (by decide)).trans h7)
        (by simp [b,Op.apply,ha12,Data.unary,Data.right]) hb10 (i+rejectionBits m)
      simp only [retryTape,hv]
      exact ⟨out,_,BlockExec.loop_pair h12 hb ho,by rw [Nat.succ_mul]; omega,hov⟩
    | some j =>
      let b := (Op.clear (12 : Fin 26)).apply a
      have hb : BlockExec tape retryBody s i b (i+rejectionBits m) (1+c+2) :=
        BlockExec.seq ha (BlockExec.branch_pair (by simpa [hv,Data.optionUnary] using ha10) (.pure (Exec.op _ _) _))
      have hnil : b 12 = .nil := by simp [b,Op.apply]
      simp only [retryTape,hv]
      exact ⟨b,_,BlockExec.loop_pair h12 hb (BlockExec.loop_nil hnil),by rw [Nat.succ_mul]; omega,
        by simpa [b,Op.apply,hv] using ha10⟩

def draw : Block 26 := .seq (.pure (.op (.clear 10))) retryLoop
def budget (m t : ℕ) := t*(trialBound m+4)+3

theorem draw_exec (m t : ℕ) (s : Store 26) (h7 : s 7 = Data.unary m) (h12 : s 12 = Data.unary t)
    (tape : ℕ → Fin 2) (i : ℕ) :
    let r := (boundedUniformProgram m t).run tape i
    ∃ out c, BlockExec tape draw s i out r.2 c ∧ c ≤ budget m t ∧
      out 10 = Data.optionUnary (r.1.map Fin.val) := by
  let a := (Op.clear (10 : Fin 26)).apply s
  have ha : Exec (.op (.clear 10)) s a 1 := Exec.op _ _
  obtain ⟨out,c,ho,hc,h10⟩ := loop_exec m t a ((ha.frame 7 (by decide)).trans h7)
    ((ha.frame 12 (by decide)).trans h12) rfl tape i
  rw [retryTape_eq_run] at ho h10
  exact ⟨out,_,BlockExec.seq (.pure ha _) ho,by unfold budget; omega,h10⟩

end OptimalSorting.UniformDrawMachine
