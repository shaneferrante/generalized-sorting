import OptimalSorting.DenseParametersMachine

namespace OptimalSorting.DensePredictorMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseBlockMachine (low low_inj)
open CallTrace Polynomial Dense Phases DenseBlock

def load : List (Op 93) := [.copy 30 76,.copy 31 11,.clear 32,.clear 33,.clear 34,.clear 35,.clear 36,.clear 37,
  .clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def save : List (Op 93) := [.copy 89 38,.copy 81 39,.copy 90 44,.copy 80 45]
def setup : Code 93 := .seq (opsCode [.copy 7 76,.copy 8 77]) (.seq (WidthMachine.code.rename (low (by decide)))
  (.seq (opsCode load) (.seq ((ParameterProgram.code DenseParametersMachine.program).rename (low (by decide))) (opsCode save))))
def code : Block 93 := .seq (.base (.pure setup)) DenseBlockMachine.code

set_option maxRecDepth 12000 in
theorem setup_exec {n : ℕ} {G : Graph n} (F : Finset (Edge G)) (cap : ℕ) (s : Store 93)
    (hn : s 76=Data.unary n) (hf : s 77=DenseNodeMachine.edges F) (hc : s 79=Data.unary cap) :
    let D := F.card ⌈/⌉ n
    let x := unitScale D
    ∃ t c, Exec setup s t c ∧ c≤WidthMachine.budget n F.card+ParameterProgram.cost (DenseParametersMachine.entry n D) DenseParametersMachine.program+51 ∧
      DenseBlockMachine.Inputs F (cutFactor*x^21) (x^7) (height (L n)) cap t := by
  let data := ((edgeList F).map Subtype.val).map SplitMachine.arcData
  let D := F.card ⌈/⌉ n
  have len : data.length=F.card := by simp [data,edgeList_length]
  let a := opsRun [.copy 7 76,.copy 8 77] s
  have ha : Exec (opsCode [.copy 7 76,.copy 8 77]) s a 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hcost,u11⟩ := WidthMachine.code_exec data n (a ∘ low (r:=19) (by decide)) (by exact hf) (by exact hn)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  rw [len] at hcost u11
  let d := opsRun load b
  have hd : Exec (opsCode load) b d 33 := opsCode_exec ..
  have b76 : b 76=Data.unary n := (hb.frame 76 (by decide)).trans hn
  have b11 : b 11=Data.unary D := (congrFun r 11).trans u11
  have rep : ParameterProgram.Represents (d ∘ low (by decide)) (DenseParametersMachine.entry n D) := by
    intro j; fin_cases j <;> simp [d,load,opsRun,Op.apply,low,Function.comp_apply,ParameterProgram.slot,DenseParametersMachine.entry,b76,b11,Data.unary]
  obtain ⟨u,l,hu,hl,out⟩ := ParameterProgram.code_exec DenseParametersMachine.program _ _ rep
  obtain ⟨f,hf',r'⟩ := hu.rename _ (low_inj _) d rfl
  have keep (j : Fin 93) (hj : 46≤j.val) : f j=d j := hf'.frame j (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ _ hj)
  let t := opsRun save f
  have ht : Exec (opsCode save) f t 9 := opsCode_exec ..
  have read (j : Fin 16) := (congrFun r' (ParameterProgram.slot j)).trans (out j)
  obtain ⟨h8,h9,h14,h15⟩ := DenseParametersMachine.outputs n D
  refine ⟨t,_,Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hf' ht))),by dsimp only [D] at hl; omega,?_⟩
  exact ⟨(keep 76 (by decide)).trans b76,(keep 77 (by decide)).trans ((hb.frame 77 (by decide)).trans hf),
    (keep 79 (by decide)).trans ((hb.frame 79 (by decide)).trans hc),(read 15).trans (congrArg Data.unary h15),
    (read 9).trans (congrArg Data.unary h9),(read 8).trans (congrArg Data.unary h8),(read 14).trans (congrArg Data.unary h14)⟩

theorem growth_poly : ∃ P : Polynomial ℕ, ∀ n, 2≤n → DenseBlockMachine.growth n (height (L n))≤P.eval n := by
  obtain ⟨A,hA⟩ := PreparationMachine.growth_poly
  obtain ⟨B,hB⟩ := VisitStackMachine.growth_poly
  refine ⟨(X+2)*A+3*(X+2)*B,?_⟩
  intro n hn
  have hb := DrawWork.height_bound n hn
  have hu := (VisitStackMachine.units_le _).trans (Nat.mul_le_mul_left 3 hb)
  simp only [DenseBlockMachine.growth,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.mul_le_mul hb (hA n)) (Nat.mul_le_mul hu (hB n))

theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (_hn : 2≤n) (cap i asks : ℕ) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 93)
    (_h76 : s 76=Data.unary n) (_h77 : s 77=DenseNodeMachine.edges F) (_h79 : s 79=Data.unary cap),
    ∃ v : Result (OrdinaryRoundMachine.State G), Traces (densePredictor F) h bits cap i (v.map OrdinaryRoundMachine.decode) ∧
      i≤v.next ∧ v.cap≤cap+DenseBlockMachine.growth n (height (L n)) ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ DenseBlockMachine.Returned v t := by
  obtain ⟨A,hA⟩ := DenseParametersMachine.cost_poly
  obtain ⟨B,hB⟩ := DenseBlockMachine.code_exec caps (X+2)
  refine ⟨4*X^2+13*(X^2+X)+82+A+B,?_⟩
  intro n G F hn cap i asks hc h bits s h76 h77 h79
  let D := F.card ⌈/⌉ n
  let x := unitScale D
  let k := height (L n)
  have dBound := (Partial.density_bounds F (by omega : 0<n)).2.1
  have hQ : Q k≤(2*(n+1))^7 := by
    have hh := (root_scale (two_le_L hn)).1.trans (DrawWork.L_upper n)
    have hl : 2*(n+1)≤(2*(n+1))^7 := by simpa using Nat.pow_le_pow_right (by positivity : 0<2*(n+1)) (show 1≤7 by decide)
    exact (show Q k≤2*(n+1) by dsimp only [k]; omega).trans hl
  have hM := Nat.pow_le_pow_left (DenseParametersMachine.unit_le n D dBound) 7
  obtain ⟨a,c,ha,ca,hs⟩ := setup_exec F cap s h76 h77 h79
  obtain ⟨v,law,hi,cv,t,l,ht,cl,tr⟩ := hB F (cutFactor*x^21) (x^7) k cap i asks (by simpa [k] using DrawWork.height_bound n hn)
    hQ hM hc h bits a hs
  refine ⟨v,@law,hi,cv,t,_,BlockExec.seq (.base (.pure ha i)) ht,?_,tr⟩
  have cc := hA n D hn dBound
  have hm := Partial.edge_count F
  simp only [eval_mul,eval_pow,eval_add,eval_X,eval_ofNat]; unfold WidthMachine.budget at ca; dsimp only [D] at cc; omega

end OptimalSorting.DensePredictorMachine
