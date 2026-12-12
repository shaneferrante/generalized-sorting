import OptimalSorting.RecursiveVisitMachine
import OptimalSorting.RecursionLevelsMachine

namespace OptimalSorting.VisitStackMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def rootInit : Code 88 := .seq (.op (.copy 30 82)) (.seq (RecursionLevelsMachine.code.rename (low (by decide)))
  (opsCode [.clear 82,.pair 83 82 31,.pair 82 83 82]))
def root : Block 88 := .seq (.base (.pure rootInit)) code

theorem root_init (k U : ℕ) (hQ : Dense.Q k≤U) (s : Store 88) (hk : s 82=Data.unary k) :
    ∃ t c, Exec rootInit s t c ∧ c≤k*RecursionLevelsMachine.stepBudget U+21 ∧ t 82=.pair (visit k) .nil := by
  let a := (Op.copy (30:Fin 88) 82).apply s
  have ha : Exec (.op (.copy 30 82)) s a 1 := .op _ _
  obtain ⟨u,c,hu,hc,u31⟩ := RecursionLevelsMachine.code_exec k U hQ (a ∘ low (r:=33) (by decide)) (by exact hk)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  let ops : List (Op 88) := [.clear 82,.pair 83 82 31,.pair 82 83 82]
  let t := opsRun ops b
  have ht : Exec (opsCode ops) b t 7 := opsCode_exec ..
  have b31 : b 31=levels k := (congrFun r 31).trans u31
  exact ⟨t,_,Exec.seq ha (Exec.seq hb ht),by omega,by simp [t,ops,opsRun,Op.apply,b31,visit]⟩

theorem growth_poly : ∃ P : Polynomial ℕ, ∀ n, DenseNodeMachine.growth n≤P.eval n := by
  obtain ⟨U,hU⟩ := ScreenTime.stage_input 0
  refine ⟨(3*X^2+2)*(U+1),?_⟩
  intro n; simp only [DenseNodeMachine.growth,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat,eval_one]
  have hh := hU n; gcongr; omega

theorem levels_poly : ∃ P : Polynomial ℕ, ∀ u, RecursionLevelsMachine.stepBudget u=P.eval u := by
  refine ⟨2*X+4*X+X*(4*X+8)+13*X+(4*X+13*(X+X))+14*X^2+19*X+X*(4*X+16)+100+15,?_⟩
  intro u; simp [RecursionLevelsMachine.stepBudget,StageArithmetic.bound]

theorem root_exec (caps heights : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F : Finset (Edge G))
    (S : Finset (Arc n)) (pred : Edge G → Bool) (_hp : ∀ e, decide (e.val∈S)=pred e) (k cut M cap i asks : ℕ)
    (_hk : Dense.B k≤heights.eval n) (_hQ : Dense.Q k≤(2*(n+1))^7) (_hM : M≤(2*(n+1))^7) (_hc : cap≤caps.eval n)
    (h : Hidden G) (bits : ℕ → Bool) (s : Store 88) (_pub : Public S cut M s)
    (_hF : s 77=edges F) (_cap : s 79=Data.unary cap) (_height : s 82=Data.unary k),
    ∃ v : Result (RecursiveProgram.Result F), Traces (RecursiveProgram.visit (DenseBlock.node pred cut M) k F) h bits cap i v ∧
      i≤v.next ∧ v.cap≤cap+units k*DenseNodeMachine.growth n ∧ ∃ t c,
      BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 root
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Public S cut M t ∧ Exit F .nil v t := by
  obtain ⟨growth,hgrowth⟩ := growth_poly
  let capMax := caps+3*heights*growth
  obtain ⟨A,hA⟩ := DenseNodeMachine.code_exec capMax
  obtain ⟨B,hB⟩ := set_costs
  obtain ⟨L,hL⟩ := levels_poly
  let U : Polynomial ℕ := (2*(X+1))^7
  refine ⟨heights*(L.comp U)+24+3*heights*(A+B),?_⟩
  intro n G F S pred hp k cut M cap i asks hk hQ hM hc h bits s pub hF hcap height
  have uval : U.eval n=(2*(n+1))^7 := by simp [U]
  have spec : NodeSpec S pred cut M (capMax.eval n) (U.eval n) (A.eval n) h bits :=
    ⟨fun F q cap i asks hq hc s hs => hA F S pred (fun e _ => hp e) cut q M cap i asks (uval ▸ hq) hM hc h bits s hs⟩
  have num := (units_le k).trans (Nat.mul_le_mul_left 3 hk)
  have safe : cap+units k*DenseNodeMachine.growth n≤capMax.eval n := by
    simp only [capMax,eval_add,eval_mul,eval_ofNat]; exact Nat.add_le_add hc (Nat.mul_le_mul num (hgrowth n))
  obtain ⟨a,l,ha,hl,a82⟩ := root_init k (U.eval n) (uval ▸ hQ) s height
  have apub : Public S cut M a := ⟨(ha.frame 76 (by decide)).trans pub.vertices,(ha.frame 78 (by decide)).trans pub.direction,
    (ha.frame 80 (by decide)).trans pub.cutoff,(ha.frame 81 (by decide)).trans pub.root⟩
  obtain ⟨v,law,hi,hc',t,c,seg,htc,pt,et⟩ := visit_exec S pred cut M _ _ _ _ h bits spec hM hB k F cap i asks .nil a
    (uval ▸ hQ) safe apub ((ha.frame 77 (by decide)).trans hF) ((ha.frame 79 (by decide)).trans hcap) a82
  have halted : t 82=.nil := by cases hx : v.value <;> simpa [hx] using et.stack
  refine ⟨v,@law,hi,hc',t,_,BlockExec.seq (.base (.pure ha i)) (seg.close halted),?_,pt,et⟩
  simp only [eval_add,eval_mul,eval_comp,eval_ofNat]; rw [hL] at hl
  have count := (Nat.lt_two_pow_self.le : k≤Dense.B k).trans hk
  have c₁ := Nat.mul_le_mul_right (L.eval (U.eval n)) count
  have c₂ := Nat.mul_le_mul_right (A.eval n+B.eval n) num
  omega

theorem word_refinement (caps heights heaps : Polynomial ℕ) : ∃ fuel time : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n}
    (F : Finset (Edge G)) (S : Finset (Arc n)) (pred : Edge G → Bool) (_hp : ∀ e, decide (e.val∈S)=pred e)
    (k cut M cap i asks : ℕ) (_hk : Dense.B k≤heights.eval n) (_hQ : Dense.Q k≤(2*(n+1))^7) (_hM : M≤(2*(n+1))^7)
    (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 88) (_pub : Public S cut M s)
    (_hF : s 77=edges F) (_cap : s 79=Data.unary cap) (_height : s 82=Data.unary k)
    (heap : HeapState 88) (_rep : StoreRep heap s) (_hh : heap.heap.Bounded) (_hlen : heap.heap.length≤heaps.eval n),
    let r := root.wordResult (Repair.graph G) 0 1 13 heap (fuel.eval n) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i asks
    ∃ v : Result (RecursiveProgram.Result F), Traces (RecursiveProgram.visit (DenseBlock.node pred cut M) k F) h bits cap i v ∧
      r.value.pc.val=root.codeSize ∧ r.nextBit=v.next ∧ r.queries=asks+v.queries ∧
      RAM.weightedInstructionBudget (RAM.wordWidth (root.compilationBound heap (fuel.eval n))) (8*fuel.eval n) ≤ time.eval n ∧
      r.value.state.readData v.cap (r.value.state.regs 79)=Data.unary v.cap ∧ r.value.state.readData 1 (r.value.state.regs 2)=Data.bit v.value.isSome ∧
      ∀ Y, v.value=some Y → r.value.state.readData (n^2*(2*n+2)) (r.value.state.regs 77)=edges Y.val := by
  obtain ⟨P,hP⟩ := root_exec caps heights
  refine ⟨P,8*P*(heaps+8*P+C (root.codeSize+92)),?_⟩
  intro n G F S pred hp k cut M cap i asks hk hQ hM hc h bits s pub hF hcap height heap rep hh hlen
  obtain ⟨v,law,_,_,t,c,ht,hcost,_,ret⟩ := hP F S pred hp k cut M cap i asks hk hQ hM hc h bits s pub hF hcap height
  obtain ⟨pc,hi,hq,g,hg,hr⟩ := ht.compile_words (by decide) heap rep hh _ hcost
  have hb (b : Bool) : (Data.bit b).nodes≤1 := by cases b <;> decide
  refine ⟨v,@law,pc,hi,hq,?_,(representedWord_readData g t _ hg hr 79 _ (by rw [ret.cap,Data.unary_nodes])).trans ret.cap,
    (representedWord_readData g t _ hg hr 2 _ (ret.flag ▸ hb _)).trans ret.flag,?_⟩
  · simp only [eval_mul,eval_add,eval_C,eval_ofNat]; unfold RAM.weightedInstructionBudget RAM.wordWidth
    apply Nat.mul_le_mul_left; have hl := Nat.log2_le_self (root.compilationBound heap (P.eval n))
    dsimp only [Block.compilationBound] at hl ⊢; omega
  · intro Y hh; have he := ret.pending Y hh
    exact (representedWord_readData g t _ hg hr 77 _ (he ▸ DenseNodeMachine.edges_nodes _)).trans he

end OptimalSorting.VisitStackMachine
