import OptimalSorting.ReplayStepMachine

namespace OptimalSorting.CanonicalReplayMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine ReplayStepMachine
variable {n : ℕ} {G : Graph n}

def stop : Block 40 := .base (.pure (.op (.clear 37)))
def body : Block 40 := .seq (.base (.pure pick)) (.branch 4 stop select)
def loop : Block 40 := .loop 37 body
def unitCost (n m quota M : ℕ) := CanonicalPickMachine.budget n m quota M+selectCost n m+6

set_option maxRecDepth 30000 in
private theorem pick_keeps : ∀ j : Fin 40, j.val∈publicRegisters → j∉pick.writes := by decide
set_option maxRecDepth 30000 in
private theorem select_keeps : ∀ j : Fin 40, j.val∈publicRegisters → j∉select.writes := by decide

set_option maxRecDepth 30000 in
theorem loop_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M k : ℕ)
    (known : ℕ → Finset ℕ) (bound : M≤B n a.edges.length+1) (hI : I.image (a.code (!rev))⊆range M) (hS : S⊆range M)
    (A T : Finset ℕ) (h : Hidden G) (s : Store 40) (hp : Public a R I S hr rev quota M known s)
    (hA : MaskAt (s 28) A (B n a.edges.length)) (hT : MaskAt (s 27) T (B n a.edges.length))
    (h37 : s 37 = Data.unary k) (acc : List Data) (h38 : s 38 = Data.list acc) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := CanonicalReplay.trace (a.layout R hr rev quota) h known I S k A T
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop s i q out i (q+z.2) c ∧
      c ≤ k*unitCost n a.edges.length quota M+1 ∧ out 38 = Data.list ((z.1.map rowData).reverse ++ acc) := by
  induction k generalizing s A T q acc with
  | zero => exact ⟨s,_,BlockExec.loop_nil h37,by simp,by simpa [CanonicalReplay.trace] using h38⟩
  | succ k ih =>
    let p := a.layout R hr rev quota
    let C := p.choices known I S A T
    obtain ⟨d,c,hd,hc,d4⟩ := pick_exec a R I S hr rev quota M A T known bound hI hS s hp hA hT
    have dp := hp.transport (fun j hj => hd.frame j (pick_keeps j hj))
    change d 4 = Data.optionUnary (CanonicalChoice.first C) at d4
    have d38 := (hd.frame 38 (by decide)).trans h38
    change ∃ (out : Store 40) (c : ℕ), BlockExec _ _ _ _ _ _ _ _ _ _ _ _ (q+(CanonicalReplay.trace p h known I S (k+1) A T).2) c ∧
      _ ∧ out 38 = Data.list (((CanonicalReplay.trace p h known I S (k+1) A T).1.map rowData).reverse ++ acc)
    cases hz : CanonicalChoice.first C with
    | none =>
      let b := (Op.clear (37 : Fin 40)).apply d
      have hb : Exec (.op (.clear 37)) d b 1 := Exec.op _ _
      have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 body s i q b i q _ :=
        BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_nil (by simpa [hz,Data.optionUnary] using d4) (.base (.pure hb i)))
      have hl : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 loop b i q b i q 1 :=
        BlockExec.loop_nil rfl
      simp only [CanonicalReplay.trace,← show C = p.choices known I S A T from rfl,hz,Nat.add_zero,List.map_nil,List.reverse_nil,List.nil_append]
      exact ⟨b,_,BlockExec.loop_pair h37 he hl,by unfold unitCost; rw [Nat.succ_mul]; omega,(hb.frame 38 (by decide)).trans d38⟩
    | some y =>
      have hy : y∈C := by unfold CanonicalChoice.first at hz; split at hz <;> first | cases hz; exact min'_mem .. | contradiction
      have hyM := mem_range.mp (hS (mem_sdiff.mp (mem_filter.mp hy).1).1)
      let U := a.neighbors R rev y \ T
      let good := U ∩ (p.truth h).good y
      obtain ⟨b,l,hb,hl,b28,b27,b37,b38⟩ := select_exec a R hr rev quota k y A T h (by omega) acc d dp.tables (hz ▸ d4)
        (hd.frame 28 (by decide) ▸ hA) (hd.frame 27 (by decide) ▸ hT) ((hd.frame 37 (by decide)).trans h37) d38 tape i q
      have he : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 body s i q b i (q+U.card) _ :=
        BlockExec.seq (.base (.pure hd i)) (BlockExec.branch_pair (show d 4 = Data.pair (Data.unary y) .nil from by simpa [hz,Data.optionUnary] using d4) hb)
      obtain ⟨out,v,ho,hv,hout⟩ := ih (insert y A) (T∪good) b (dp.transport (fun j hj => hb.frame j (select_keeps j hj)))
        b28 b27 b37 (rowData good :: acc) b38 (q+U.card)
      simp only [CanonicalReplay.trace,← show C = p.choices known I S A T from rfl,hz]
      refine ⟨out,1+(1+c+(1+l))+v,?_,by unfold unitCost at *; rw [Nat.succ_mul]; omega,?_⟩
      · simpa only [U,Nat.add_assoc] using BlockExec.loop_pair h37 he ho
      · simpa [List.append_assoc,good,U,p] using hout

def init : List (Op 40) := [.clear 27,.clear 28,.clear 38,.clear 39]
def reverseRegs : Fin 5 → Fin 40 := ![0,39,1,38,2]
theorem reverse_inj : Function.Injective reverseRegs := by decide
def code : Block 40 := .seq (.base (.pure (opsCode init))) (.seq loop (.base (.pure (restoreLoop.rename reverseRegs))))
def budget (n m quota M k : ℕ) := k*unitCost n m quota M+6*k+13

set_option maxRecDepth 30000 in
theorem code_exec (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota M k : ℕ)
    (known : ℕ → Finset ℕ) (bound : M≤B n a.edges.length+1) (hI : I.image (a.code (!rev))⊆range M) (hS : S⊆range M)
    (h : Hidden G) (s : Store 40) (hp : Public a R I S hr rev quota M known s) (h37 : s 37 = Data.unary k)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := CanonicalReplay.trace (a.layout R hr rev quota) h known I S k ∅ ∅
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+z.2) c ∧
      c ≤ budget n a.edges.length quota M k ∧ out 39 = Data.list (z.1.map rowData) := by
  let d := opsRun init s
  have hd : Exec (opsCode init) s d 9 := opsCode_exec ..
  have save : ∀ j : Fin 40, j.val∈publicRegisters → j ∉ (opsCode init).writes := by decide
  obtain ⟨g,c,hg,hc,g38⟩ := loop_exec a R I S hr rev quota M k known bound hI hS ∅ ∅ h d
    (hp.transport (fun j hj => hd.frame j (save j hj))) (emptyMask _) (emptyMask _) h37 [] rfl tape i q
  let z := CanonicalReplay.trace (a.layout R hr rev quota) h known I S k ∅ ∅
  obtain ⟨u,hu,_,u1,_,_⟩ := restoreLoop_exec (z.1.map rowData).reverse [] (g ∘ reverseRegs)
    (by simpa [reverseRegs,z] using g38) (by simpa [reverseRegs,d,init,opsRun,Op.apply,Data.list] using hg.frame 39 (by decide))
  obtain ⟨out,ho,r⟩ := hu.rename _ reverse_inj g rfl
  have hlen : z.1.length≤k := (CanonicalReplay.bounded ..).1
  exact ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hg (.base (.pure ho i))),by
    simp only [List.length_reverse,List.length_map]; unfold budget; omega,by simpa using (congrFun r 1).trans u1⟩

end OptimalSorting.CanonicalReplayMachine
