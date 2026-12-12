import OptimalSorting.HighProbabilityValidation
import OptimalSorting.ColumnTestRAM

/-! The validator reuses the physical comparison and tally instructions. Its
input is the frozen edge table and its sampled offsets, in their original order. -/
namespace OptimalSorting.HighProbability.ValidationMachine
open Model SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine TallyMachine CellScanMachine
variable {n m k : ℕ} {G : Graph n}

def cells (entries : Fin m → Edge G × Bool) :=
  List.ofFn (fun j => optionData (some (arcValue (entries j))))

def invert : Code 26 := .seq (.op (.clear 3)) (.branch 2 (.op (.pair 2 3 3)) (.op (.clear 2)))

private theorem invert_exec (s : Store 26) (b : Bool) (h : s 2 = Data.bit b) :
    ∃ out, Exec invert s out 4 ∧ out 2 = Data.bit (!b) := by
  let a := (Op.clear (3:Fin 26)).apply s
  have start : Exec (.op (.clear 3)) s a 1 := .op _ _
  have a2 := (start.frame 2 (by decide)).trans h
  cases b with
  | false => exact ⟨_,.seq start (.branch_nil a2 (.op _ a)),by simp [Op.apply,a,Data.bit]⟩
  | true => exact ⟨_,.seq start (.branch_pair a2 (.op _ a)),rfl⟩

def check : Block 26 := .seq tallyBlock (.base (.pure (.seq (ThresholdMachine.test 3 4) invert)))
def checkBudget (n m t k : ℕ) := rawBudget n m k + ThresholdMachine.testCost t m k k 3 4 + 12

structure Inputs (entries : Fin m → Edge G × Bool) (t : ℕ) (w : Tape k (Fin m)) (s : Store 26) : Prop where
  samples : s 14 = Data.list (List.ofFn fun j => Data.unary (w j).val)
  frozen : s 15 = Data.list (cells entries)
  threshold : s 18 = Data.unary t
  width : s 19 = Data.unary m
  count : s 20 = Data.unary k

theorem check_exec (entries : Fin m → Edge G × Bool) (t : ℕ) (w : Tape k (Fin m)) (h : Hidden G)
    (s : Store 26) (hin : Inputs entries t w s) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 0 1 13
      check s i q out i (q+k) c ∧ c ≤ checkBudget n m t k ∧
      out 2 = Data.bit (! (Model.run h (fun _ => false) (Mask.positive (validationSlots entries) t w) 0).value) := by
  let slots := validationSlots entries
  have physical (z : Fin m) : (cells entries)[z.val]?.getD .nil = optionData ((slots z).map arcValue) := by
    simp [cells,slots,validationSlots]
  have ofn : (List.ofFn w).map (fun z => Data.unary z.val) = List.ofFn (fun j => Data.unary (w j).val) := by
    rw [List.map_ofFn]; rfl
  obtain ⟨a,l,ha,hl,ac⟩ := tally_exec slots (cells entries) physical h (List.ofFn w) s
    (ofn ▸ hin.samples) hin.frozen tape i q
  let bad := (List.ofFn w).countP (Mask.bad h slots)
  obtain ⟨b,v,hb,hv,b2⟩ := ThresholdMachine.test_exec 3 4 t m k bad a
    ((ha.frame 18 (by decide)).trans hin.threshold) ((ha.frame 19 (by decide)).trans hin.width)
    ((ha.frame 20 (by decide)).trans hin.count) ac
  obtain ⟨out,ho,out2⟩ := invert_exec b _ b2
  have cost : ThresholdMachine.testCost t m k bad 3 4 ≤ ThresholdMachine.testCost t m k k 3 4 := by
    have atmost : bad ≤ k := by simpa [bad] using (List.countP_le_length (l:=List.ofFn w) (p:=Mask.bad h slots))
    unfold ThresholdMachine.testCost ThresholdMachine.scaledCost; gcongr
  have allLive : (List.ofFn w).countP (fun z => (slots z).isSome) = k := by simp [slots,validationSlots]
  rw [allLive] at ha
  refine ⟨out,_,.seq ha (.base (.pure (.seq hb ho) i)),?_,?_⟩
  · rw [List.length_ofFn] at hl; unfold checkBudget; omega
  · simpa only [Mask.positive_run,bad,Mask.count_hits,slots] using out2

def wordResult (h : Hidden G) (heap : HeapState 26) (t : ℕ) (tape : ℕ → Fin 2) (i q : ℕ) :=
  check.wordResult (Repair.graph G) 0 1 13 heap (checkBudget n m t k)
    (fun z => z.answer (Repair.hidden h)) tape i q

theorem check_words (entries : Fin m → Edge G × Bool) (t : ℕ) (w : Tape k (Fin m)) (h : Hidden G)
    (s : Store 26) (hin : Inputs entries t w s) (heap : HeapState 26) (hs : StoreRep heap s)
    (hh : heap.heap.Bounded) (tape : ℕ → Fin 2) (i q : ℕ) :
    let r := wordResult (m:=m) (k:=k) h heap t tape i q
    r.value.pc.val = check.codeSize ∧ r.nextBit = i ∧ r.queries = q+k ∧
      r.value.state.readData 1 (r.value.state.regs 2) =
        Data.bit (! (Model.run h (fun _ => false) (Mask.positive (validationSlots entries) t w) 0).value) := by
  obtain ⟨b,c,he,hc,h2⟩ := check_exec entries t w h s hin tape i q
  obtain ⟨pc,hi,hq,out,hw,hr⟩ := he.compile_words (by decide) heap hs hh _ hc
  have small (v : Bool) : (Data.bit v).nodes ≤ 1 := by cases v <;> decide
  exact ⟨pc,hi,hq,(representedWord_readData out b _ hw hr 2 1 (h2 ▸ small _)).trans h2⟩

/-- The active validator has t < m ≤ n²; even off a good history its
number of sampled indices is bounded by 2240 n² (n+2). -/
theorem check_fuel : ∃ P : Polynomial ℕ, ∀ n m t k,
    t ≤ m → m ≤ n^2 → k ≤ 2240*n^2*(n+2) → checkBudget n m t k ≤ P.eval n := by
  let x : Polynomial ℕ := Polynomial.X
  let y := x^2
  let z := 2240*y*(x+2)
  let scaled := fun a b C : Polynomial ℕ => b*(4*a+8)+C*(4*(a*b)+8)+2*C+25
  let fuel := z*(4*y+2*x+36)+1+(scaled y z 3+scaled y z 4+5*(4*y*z)+19)+12
  refine ⟨fuel,?_⟩
  intro n m t k ht hm hk
  simp only [checkBudget,rawBudget,ThresholdMachine.testCost,ThresholdMachine.scaledCost,
    fuel,scaled,z,y,x,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
  gcongr <;> omega

theorem check_time (H : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m t k (heap : HeapState 26),
    t ≤ m → m ≤ n^2 → k ≤ 2240*n^2*(n+2) → heap.heap.length ≤ H.eval n →
    let b := checkBudget n m t k
    RAM.weightedInstructionBudget (RAM.wordWidth (check.compilationBound heap b)) (8*b) ≤ P.eval n := by
  obtain ⟨fuel,price⟩ := check_fuel
  refine ⟨8*fuel*(H+8*fuel+Polynomial.C (check.codeSize+30)),?_⟩
  intro n m t k heap ht hm hk hh
  have cap := price n m t k ht hm hk
  have word : RAM.wordWidth (check.compilationBound heap (checkBudget n m t k))+1 ≤
      heap.heap.length+8*checkBudget n m t k+(check.codeSize+30) := by
    have len := Nat.log2_le_self (check.compilationBound heap (checkBudget n m t k))
    unfold RAM.wordWidth; dsimp only [Block.compilationBound] at len ⊢; omega
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_C]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 cap) (word.trans (by gcongr))

end OptimalSorting.HighProbability.ValidationMachine
