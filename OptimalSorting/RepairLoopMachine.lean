import OptimalSorting.RepairRoundMachine

namespace OptimalSorting.RepairLoopMachine
open Model GeneralizedSorting Machine QueryRAM
open RepairProcedures (packed)
open RepairEffects (optionData envData iteration tick tickProgram conclude finishIter)
open RepairTape (observe)
variable {n : ℕ} {G : Graph n}

def low : Fin 32 → Fin 38 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := fun _ _ eq => Fin.ext (congrArg (fun j : Fin 38 => j.val) eq)
def setup : List (Op 38) := [.right 36 36,.pair 0 35 37]
def body : Block 38 := .seq (.base (.pure (opsCode setup))) (.seq (tick.code.rename low) (.base (.pure (.op (.copy 35 0)))))
def finish : Code 38 := .seq (.op (.pair 0 35 37)) (finishIter.code.rename low)
def code : Block 38 := .seq (.loop 36 body) (.base (.pure finish))

theorem high (b : Block 32) (r : Fin 38) (hr : 32≤r.val) : r∉(b.rename low).writes := by
  rw [Block.rename_writes]; intro he; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he; exact Nat.not_le_of_gt j.isLt hr

theorem run (P : PredictedEdges (Repair.graph G)) (trials : ℕ) (hk : trials≤9*(n+1)) (k : ℕ) (x : Option (RepairState n))
    (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ) (s : Store 38)
    (h35 : s 35=optionData packed x) (h36 : s 36=Data.unary k) (h37 : s 37=envData P trials) :
    let z := observe h bits (iteration P trials k x) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code s i q t z.nextBit (q+z.queries) c ∧
      c≤k*(tick.budget.eval n+9)+finishIter.budget.eval n+4 ∧ t 0=optionData packed z.value := by
  induction k generalizing x i q s with
  | zero =>
    let a := (Op.pair (0:Fin 38) 35 37).apply s
    have ha : Exec (.op (.pair 0 35 37)) s a 1 := .op _ _
    obtain ⟨u,c,hu,hc,u0,_⟩ := RepairEffects.conclude_ok P trials x (a ∘ low) (by simp [low,a,Op.apply,h35,h37])
    obtain ⟨t,ht,r⟩ := hu.rename low low_inj a rfl
    exact ⟨t,_,BlockExec.seq (.loop_nil h36) (.base (.pure (Exec.seq ha ht) _)),by simp only [Nat.zero_mul,Nat.zero_add]; omega,(congrFun r 0).trans u0⟩
  | succ k ih =>
    let a := opsRun setup s
    have ha : Exec (opsCode setup) s a 5 := opsCode_exec ..
    let z := observe h bits (tickProgram P trials x) i
    obtain ⟨u,c,hu,hc,u0,_⟩ := RepairEffects.tick_ok P trials hk x h bits i (a ∘ low) q (by simp [low,a,setup,opsRun,Op.apply,h35,h37])
    obtain ⟨b,hb,r⟩ := hu.rename low low_inj a rfl
    let d := (Op.copy (35:Fin 38) 0).apply b
    have hd : Exec (.op (.copy 35 0)) b d 1 := .op _ _
    have b36 : b 36=Data.unary k := (hb.frame 36 (high _ _ (by decide))).trans (by simp [a,setup,opsRun,Op.apply,h36,Data.unary,Data.right])
    have b37 : b 37=envData P trials := (hb.frame 37 (high _ _ (by decide))).trans h37
    have part : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 body s i q d z.nextBit (q+z.queries) _ :=
      BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (.base (.pure hd _)))
    obtain ⟨t,l,ht,hl,t0⟩ := ih z.value z.nextBit (q+z.queries) d ((congrFun r 0).trans u0) b36 b37
    simp only [iteration,RepairTape.observe_bind]
    cases ht with
    | seq hloop hfinish =>
      have he := BlockExec.seq (BlockExec.loop_pair h36 part hloop) hfinish
      exact ⟨t,_,(Nat.add_assoc ..) ▸ he,by rw [Nat.succ_mul]; omega,t0⟩

theorem repair_exec (P : PredictedEdges (Repair.graph G)) (trials fuel : ℕ) (hk : trials≤9*(n+1))
    (h : Hidden G) (bits : ℕ → Bool) (i q : ℕ) (s : Store 38)
    (h35 : s 35=optionData packed (some (repairInitial P))) (h36 : s 36=Data.unary fuel) (h37 : s 37=envData P trials) :
    let z := observe h bits (repairLoop P trials fuel (repairInitial P)) i
    ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code s i q t z.nextBit (q+z.queries) c ∧
      c≤fuel*(tick.budget.eval n+9)+finishIter.budget.eval n+4 ∧ t 0=optionData packed z.value := by
  rw [← RepairEffects.iteration_some]; exact run P trials hk fuel _ h bits i q s h35 h36 h37

end OptimalSorting.RepairLoopMachine
