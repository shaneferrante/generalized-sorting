import OptimalSorting.DenseNodeOutput

namespace OptimalSorting.DenseNodeMachine
open Model Incidences Finset SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def skipNode : List (Op 76) := [.copy 0 73,.copy 1 72,.clear 2,.pair 2 2 2]
def active : Block 76 := .seq (.base (.pure prepare))
  (.seq ((StageCallMachine.code true 0).rename (low (by decide))) (.base (.pure output)))
def code : Block 76 := .seq (.base (.pure guard)) (.branch 2 (.base (.pure (opsCode skipNode))) active)

def padding_pos (n D : ℕ) (hn : 0<n) (hd : 0<D) : (PairParameters.padding n D).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
def seeded (F : Finset (Edge G)) (pred : Edge G → Bool) (D q M cap i : ℕ) (hd : 0<D) (hn : 0<n) (h : Hidden G) (bits : ℕ → Bool) :=
  let a := predictArray F pred D
  StageCallMachine.result true 0 a a.allSlots (Subset.refl _) hd (padding_pos n D hn hd) q M cap i h (SamplerWork.coinTape bits)

def result (F : Finset (Edge G)) (pred : Edge G → Bool) (cut q M cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool) :=
  let D := F.card ⌈/⌉ n
  if ok : cut≤D ∧ 0<D ∧ 0<n then (seeded F pred D q M cap i ok.2.1 ok.2.2 h bits).map (DenseNode.hold (predictArray F pred D))
  else CallTrace.pure F cap i

def overhead (n m D : ℕ) := WidthMachine.budget n m+5*D+setupBudget n m+19*m+70

theorem overhead_poly : ∃ P : Polynomial ℕ, ∀ n m D, m≤n^2 → D≤n → overhead n m D≤P.eval n := by
  let m : Polynomial ℕ := X^2
  let copy := m*(7*X+28)+13*m+(X+m+1)*(4*(X+m)+8)+5*(X+m)+74
  let table := m*(copy+17)+13
  let split := 2*(18*m+20+table)+3
  refine ⟨4*m+13*(m+X)+30+5*X+(m*(8*X+41)+split+8*m+57)+19*m+70,?_⟩
  intro n k D hk hD
  simp only [m,copy,table,split,overhead,WidthMachine.budget,setupBudget,SplitMachine.budget,SplitMachine.sideBudget,CopyTable.budget,
    PositionMachine.copyBudget,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat,eval_one]
  gcongr

set_option maxRecDepth 20000 in
theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (S : Finset (Arc n)) (pred : Edge G → Bool) (_hp : ∀ e∈F, decide (e.val∈S)=pred e)
    (cut q M cap i asks : ℕ) (_hq : q≤(2*(n+1))^7) (_hM : M≤(2*(n+1))^7) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 76) (_hs : Inputs F S cut q M cap s),
    let v := result F pred cut q M cap i h bits
    Traces (DenseNode.nodeFilter pred cut q M F) h bits cap i v ∧ i≤v.next ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13
        code s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨A,hA⟩ := StageCallMachine.fuel_polynomial true 0 caps
  obtain ⟨B,hB⟩ := overhead_poly
  refine ⟨A+B,?_⟩
  intro n G F S pred hp cut q M cap i asks hq hM hc h bits s hs
  let D := F.card ⌈/⌉ n
  have hm := Partial.edge_count F
  have hD : D≤n := by
    by_cases hn : 0<n
    · exact (Partial.density_bounds F hn).2.1
    · simp [D,show n=0 by omega]
  have oh := hB n F.card D hm hD
  obtain ⟨g,kg,hg,hkg,g65,g2⟩ := guard_exec F cut s hs.vertices hs.physical hs.cutoff
  have keep : Inputs F S cut q M cap g :=
    ⟨(hg.frame 64 (by decide)).trans hs.vertices,(hg.frame 66 (by decide)).trans hs.scale,
     (hg.frame 67 (by decide)).trans hs.root,(hg.frame 72 (by decide)).trans hs.allowance,
     (hg.frame 73 (by decide)).trans hs.physical,(hg.frame 74 (by decide)).trans hs.prediction,
     (hg.frame 75 (by decide)).trans hs.cutoff⟩
  by_cases ok : cut≤D ∧ 0<D ∧ 0<n
  · let a := predictArray F pred D
    let v := seeded F pred D q M cap i ok.2.1 ok.2.2 h bits
    obtain ⟨d,k,hd,hk,din⟩ := prepare_exec F S pred hp cut q M cap D g keep g65
    obtain ⟨law,hi,u,c,hu,hc',u1,u2,u0⟩ := StageCallMachine.block_exec true 0 a a.allSlots (Subset.refl _) ok.2.1
      (padding_pos n D ok.2.2 ok.2.1) q M cap i asks h bits (d ∘ low (by decide)) din
    obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) d rfl
    have safe : (73:Fin 76)∉((StageCallMachine.code true 0).rename (low (by decide))).writes := by
      rw [Block.rename_writes]; rintro hm; obtain ⟨j,_,eq⟩ := mem_image.mp hm
      have hh := congrArg Fin.val eq; exact (Nat.ne_of_lt j.isLt) hh
    obtain ⟨t,z,ht,hz,ret⟩ := output_exec F pred D v f ((hf.frame 73 safe).trans ((hd.frame 73 (by decide)).trans keep.physical))
      ((congrFun r 1).trans u1) ((congrFun r 2).trans u2) (fun x hx => (congrFun r 0).trans (u0 x hx))
    have run := BlockExec.seq (.base (.pure hg i)) (BlockExec.branch_pair (a:=.base (.pure (opsCode skipNode)))
      (by simpa [ok,D,Data.bit] using g2) (BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hf (.base (.pure ht _)))))
    have bound := hA n F.card D q M cap hm hD hq hM hc
    have len : a.edges.length=F.card := edgeList_length F
    rw [len] at hc'
    change c≤StageCallMachine.budget true 0 n F.card D q M cap at hc'
    simp only [result,DenseNode.nodeFilter,dif_pos (show cut≤F.card ⌈/⌉ n ∧ 0<F.card ⌈/⌉ n ∧ 0<n from ok)]
    refine ⟨law.map (DenseNode.hold a),hi,t,_,run,?_,ret⟩
    simp only [eval_add]; unfold overhead at oh; dsimp only [D] at *; omega
  · let t := opsRun skipNode g
    have ht : Exec (opsCode skipNode) g t 9 := opsCode_exec ..
    have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code s i asks t i asks (1+kg+(1+9)) := BlockExec.seq (.base (.pure hg i)) (BlockExec.branch_nil (b:=active)
      (by simpa [D,ok,Data.bit] using g2) (.base (.pure ht i)))
    simp only [result,DenseNode.nodeFilter,dif_neg (show ¬(cut≤F.card ⌈/⌉ n ∧ 0<F.card ⌈/⌉ n ∧ 0<n) from ok)]
    refine ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,t,_,run,?_,keep.allowance,rfl,?_⟩
    · simp only [eval_add]; unfold overhead at oh; dsimp only [D] at *; omega
    · rintro U ⟨⟩; exact keep.physical

end OptimalSorting.DenseNodeMachine
