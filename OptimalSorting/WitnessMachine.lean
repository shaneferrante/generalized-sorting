import OptimalSorting.SampledColumnsRAM

namespace OptimalSorting.WitnessMachine
open Model Finset SampleCount PairParameters GeneralizedSorting GeneralizedSorting.Machine RandomRAM
variable {n : ℕ} {G : Graph n}

def domainCode : Code 26 := ThresholdMachine.scaled 22 25 2
def setup : Code 26 := .seq domainCode (.seq (opsCode [.copy 7 2,.copy 0 2])
  (.seq (OffsetTable.code.rename (TallyMachine.low (by decide))) (.op (.copy 14 1))))
def block : Block 26 := .seq (.pure setup) VectorMachine.block

def domain (n D : ℕ) := (padding n D).card
theorem domain_eq (n D : ℕ) : domain n D = 2*n*D := by simp [domain,padding]

def item (n D : ℕ) (j : Fin (domain n D)) := ((padding n D).orderIsoOfFin rfl) j

theorem item_val (n D : ℕ) (j : Fin (domain n D)) : (item n D j).val = j.val := by
  simp [item,Finset.coe_orderIsoOfFin_apply,Finset.orderEmbOfFin_apply,padding,sort_range]
  exact List.getElem_range (by simpa [domain,padding] using j.isLt)

def indices {d k : ℕ} (w : Tape k (Fin d)) := Data.list (List.ofFn fun j => Data.unary (w j).val)
def witnesses {k : ℕ} (n D : ℕ) (w : Tape k (padding n D)) := Data.list (List.ofFn fun j => Data.unary (w j).val)

theorem indices_eq {k : ℕ} (n D : ℕ) (w : Tape k (Fin (domain n D))) :
    indices w = witnesses n D (fun j => item n D (w j)) := by simp [indices,witnesses,item_val]

def setupCost (n D : ℕ) := ThresholdMachine.scaledCost n D 2 + 4*(2*n*D)+12

theorem setup_exec (n D : ℕ) (s : Store 26) (h22 : s 22 = Data.unary n) (h25 : s 25 = Data.unary D) :
    ∃ out, Exec setup s out (setupCost n D) ∧ out 7 = Data.unary (domain n D) ∧
      out 14 = Data.list (List.ofFn (fun j : Fin (domain n D) => Data.unary j.val)) := by
  obtain ⟨a,ha,ha2⟩ := ThresholdMachine.scaled_exec 22 25 (by decide) n D 2 s h22 h25
  let ops : List (Op 26) := [.copy 7 2,.copy 0 2]
  let b := opsRun ops a
  have hb : Exec (opsCode ops) a b 5 := opsCode_exec ..
  have hb7 : b 7 = Data.unary (domain n D) := by simp [b,ops,opsRun,Op.apply,ha2,domain_eq]
  obtain ⟨u,hu,hu1⟩ := OffsetTable.code_exec (domain n D) (b ∘ TallyMachine.low (by decide))
    (by simp [b,ops,opsRun,Op.apply,ha2,domain_eq,TallyMachine.low,Function.comp_apply])
  obtain ⟨f,hf,hr⟩ := hu.rename _ (TallyMachine.low_inj _) b rfl
  let t := (Op.copy (14 : Fin 26) 1).apply f
  have ht : Exec (.op (.copy 14 1)) f t 1 := Exec.op _ _
  refine ⟨t,?_,(ht.frame 7 (by decide)).trans ((hf.frame 7 (by decide)).trans hb7),
    by simpa [t,Op.apply] using (congrFun hr 1).trans hu1⟩
  have hh := Exec.seq ha (Exec.seq hb (Exec.seq hf ht))
  convert hh using 1; unfold setupCost; rw [domain_eq]; omega

def budget (n D N cap : ℕ) := setupCost n D+VectorMachine.budget (2*n*D) N cap+1

theorem block_exec (n D N cap i : ℕ) (tape : ℕ → Fin 2) (s : Store 26) (h22 : s 22 = Data.unary n)
    (h25 : s 25 = Data.unary D) (h16 : s 16 = Data.unary N) (h15 : s 15 = Data.unary cap) :
    let v := VectorDraw.choices (domain n D) tape N cap i
    ∃ out c, BlockExec tape block s i out v.next c ∧ c ≤ budget n D N cap ∧
      out 15 = Data.unary v.cap ∧ out 18 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → out 21 = indices w := by
  obtain ⟨a,ha,ha7,ha14⟩ := setup_exec n D s h22 h25
  obtain ⟨out,c,hc,hb,hcap,hok,h21⟩ := VectorMachine.block_exec (fun j : Fin (domain n D) => Data.unary j.val)
    tape N cap i a ha7 ha14 ((ha.frame 15 (by decide)).trans h15) ((ha.frame 16 (by decide)).trans h16)
  refine ⟨out,_,BlockExec.seq (.pure ha i) hc,?_,hcap,hok,h21⟩
  rw [domain_eq] at hb; unfold budget; omega

theorem compile_witnesses {β : Type} (D N cap i : ℕ) (hp : (padding n D).Nonempty) (h : Hidden G)
    (bits : ℕ → Bool) (rescue : Model.Program G β) (finish : Tape N (padding n D) → FiniteProgram G β) :
    let v := VectorDraw.choices (domain n D) (SamplerWork.coinTape bits) N cap i
    let z := Model.run h bits (match v.value with
      | none => rescue
      | some w => FairCompiler.compile rescue (finish (fun j => item n D (w j))) v.cap) v.next
    Model.run h bits (FairCompiler.compile rescue (((FiniteProgram.fromSet _ hp).vector N).bind finish) cap) i =
      ⟨z.value,z.queries,v.next-i+z.bits⟩ := by
  have hh := VectorDraw.compile_vector hp.card_pos (item n D) h bits rescue N cap i finish
  cases hv : (VectorDraw.choices (padding n D).card (SamplerWork.coinTape bits) N cap i).value <;>
    simpa only [domain,FiniteProgram.fromSet,item,hv] using hh

end OptimalSorting.WitnessMachine
