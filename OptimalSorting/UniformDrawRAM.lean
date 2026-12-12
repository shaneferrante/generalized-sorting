import OptimalSorting.UniformDrawMachine
import GeneralizedSorting.FrozenTestWords

namespace OptimalSorting.UniformDrawMachine
open GeneralizedSorting GeneralizedSorting.Machine GeneralizedSorting.RandomRAM

def inputStore (m cap : ℕ) : Store 26 := fun r =>
  if r=7 then Data.unary m else if r=12 then Data.unary cap else .nil

def inputHeap (m cap : ℕ) : HeapState 26 :=
  let d := pack [] (Data.unary m)
  let t := pack d.1 (Data.unary cap)
  ⟨t.1,fun r => if r=7 then d.2 else if r=12 then t.2 else 0⟩

theorem input_rep (m cap : ℕ) : StoreRep (inputHeap m cap) (inputStore m cap) := by
  obtain ⟨_,_,hm⟩ := pack_spec [] (Data.unary m)
  obtain ⟨hp,_,ht⟩ := pack_spec (pack [] (Data.unary m)).1 (Data.unary cap)
  intro r
  by_cases h : r=7
  · simpa [inputHeap,inputStore,h] using hm.prefix hp
  · by_cases j : r=12
    · simpa [inputHeap,inputStore,h,j] using ht
    · simp only [inputHeap,inputStore,h,j,if_false]; exact Represents.nil

theorem input_size (m cap : ℕ) : (inputHeap m cap).heap.length = m+cap := by
  simp only [inputHeap,(pack_spec _ _).2.1,List.length_nil,Nat.zero_add,Data.unary_nodes]

def choice (m : ℕ) : Data → Option (Fin m)
  | .nil => none
  | .pair x _ => if h : x.nodes<m then some ⟨x.nodes,h⟩ else none

theorem choice_option (m : ℕ) (x : Option (Fin m)) : choice m (Data.optionUnary (x.map Fin.val)) = x := by
  cases x <;> simp [choice,Data.optionUnary,Data.unary_nodes]

def sample (m cap : ℕ) (tape : ℕ → Fin 2) (i : ℕ) : Option (Fin m) × ℕ :=
  let r := draw.wordResult (inputHeap m cap) (budget m cap) tape i
  (choice m (r.1.state.readData (m+1) (r.1.state.regs 10)),r.2)

theorem sample_eq (m cap : ℕ) (tape : ℕ → Fin 2) (i : ℕ) :
    sample m cap tape i = (boundedUniformProgram m cap).run tape i := by
  obtain ⟨s,c,he,hc,ho⟩ := draw_exec m cap (inputStore m cap) (by simp [inputStore]) (by simp [inputStore]) tape i
  obtain ⟨_,hi,out,hw,hr⟩ := he.compile_words (inputHeap m cap) (input_rep m cap)
    (pack_bounded _ _ (pack_bounded [] _ (by intro p hp; simp at hp))) (budget m cap) hc
  have size (x : Option (Fin m)) : (Data.optionUnary (x.map Fin.val)).nodes ≤ m+1 := by
    cases x with
    | none => simp [Data.optionUnary,Data.nodes]
    | some v => simp [Data.optionUnary,Data.nodes,Data.unary_nodes]; have := v.isLt; omega
  have h10 := QueryRAM.representedWord_readData out s _ hw hr 10 (m+1) (ho ▸ size _)
  apply Prod.ext
  · exact (congrArg (choice m) (h10.trans ho)).trans (choice_option ..)
  · exact hi

def weightedBound (m cap : ℕ) :=
  let b := budget m cap
  7*b*(m+cap+7*b+draw.codeSize+30)

theorem weighted_budget (m cap : ℕ) :
    RAM.weightedInstructionBudget (RAM.wordWidth (draw.compilationBound (inputHeap m cap) (budget m cap)))
      (7*budget m cap) ≤ weightedBound m cap := by
  unfold weightedBound RAM.weightedInstructionBudget RAM.wordWidth
  apply Nat.mul_le_mul_left
  have hh := Nat.log2_le_self (draw.compilationBound (inputHeap m cap) (budget m cap))
  simp only [Block.compilationBound,input_size] at hh ⊢
  omega

theorem weighted_mono {d D t T : ℕ} (hd : d≤D) (ht : t≤T) : weightedBound d t ≤ weightedBound D T := by
  dsimp only [weightedBound,budget,trialBound]
  gcongr

end OptimalSorting.UniformDrawMachine
