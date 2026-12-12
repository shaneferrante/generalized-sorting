import OptimalSorting.CanonicalMasksMachine

namespace OptimalSorting.CanonicalPickMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine CanonicalMasksMachine SparseMark
variable {n : ℕ} {G : Graph n}

def setup : List (Op 38) := [.copy 0 35,.copy 1 33,.copy 2 34,.clear 3,.clear 4,.clear 10]
def code : Code 38 := .seq CanonicalMasksMachine.code (.seq (opsCode setup) (sourceLoop.rename (lift (by decide))))
def budget (n m quota M : ℕ) := M*CanonicalMasksMachine.unitCost n m quota+M*(12*M+24)+23

set_option maxRecDepth 20000 in
theorem code_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (quota M : ℕ) (S A T : Finset ℕ) (known : ℕ → Finset ℕ) (bound : M≤B n a.edges.length+1)
    (hI : I.image (a.code (!rev))⊆range M) (hS : S⊆range M)
    (s : Store 38) (hs : Inputs a R rev quota A T S s) (hm : s 31 = Data.unary M)
    (h35 : s 35 = columnsData (directedColumns (SearchPrecedence.edges M (a.layout R hr rev quota) I known))) :
    let p := a.layout R hr rev quota
    ∃ out c, Exec code s out c ∧ c ≤ budget n a.edges.length quota M ∧ out 4 = Data.optionUnary (CanonicalChoice.first (p.choices known I S A T)) := by
  let p := a.layout R hr rev quota
  let ac := remainingBits (CanonicalChoice.activeColumns M p A T)
  let flags := remainingBits (SearchPrecedence.restrict M (S \ A))
  let cols := directedColumns (SearchPrecedence.edges M p I known)
  obtain ⟨d,c,hd,hc,d33,d34⟩ := CanonicalMasksMachine.code_exec a R hr rev quota M A T S bound s hs hm
  let g := opsRun setup d
  have hg : Exec (opsCode setup) d g 13 := opsCode_exec ..
  obtain ⟨v,l,hv,hl,_,v4⟩ := sourceLoop_exec ac cols flags 0 (g ∘ lift (by decide))
    (by simpa [g,setup,opsRun,Op.apply,Function.comp_apply,lift,cols,p] using (hd.frame 35 (by decide)).trans h35)
    (by simpa [g,setup,opsRun,Op.apply,Function.comp_apply,lift,ac,p,bitmap] using d33)
    (by simpa [g,setup,opsRun,Op.apply,Function.comp_apply,lift,flags,bitmap] using d34) rfl rfl rfl
  obtain ⟨out,ho,r⟩ := hv.rename _ (lift_inj _) g rfl
  have eq := CanonicalChoice.source_scan M p I S A T known hI hS
  have h4 : out 4 = Data.optionUnary (CanonicalChoice.first (p.choices known I S A T)) :=
    (congrFun r 4).trans (v4.trans (congrArg Data.optionUnary eq))
  simp only [cols,ac,directedColumns_length,remainingBits_length] at hl
  exact ⟨out,_,Exec.seq hd (Exec.seq hg ho),by unfold budget; omega,h4⟩

end OptimalSorting.CanonicalPickMachine
