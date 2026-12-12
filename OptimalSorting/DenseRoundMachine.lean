import OptimalSorting.DensePredictorRAM
import OptimalSorting.StateMergeMachine

namespace OptimalSorting.DenseRoundMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open EdgeMatrixMachine (matrix)
open OrdinaryRoundMachine (State decode)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤98) : Fin r → Fin 98 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤98) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 98 => j.val) e)

def frame {r : ℕ} (b : Block r) (hr : r≤98) (j : Fin 98) (hj : r≤j.val) : j∉(b.rename (low hr)).writes := by
  rw [Block.rename_writes]; intro hm; obtain ⟨v,_,rfl⟩ := mem_image.mp hm; exact Nat.not_le_of_gt v.isLt hj

structure Inputs (z : State G) (cut cap : ℕ) (s : Store 98) : Prop where
  vertices : s 96=Data.unary n
  cutoff : s 95=Data.unary cut
  pending : s 77=edges z.1
  direction : s 78=matrix z.2
  allowance : s 79=Data.unary cap

structure Returned (v : Result (State G)) (s : Store 98) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  output : ∀ z, v.value=some z → s 77=edges z.1 ∧ s 78=matrix z.2

def prepare : List (Op 98) := [.copy 76 96,.copy 80 95,.copy 93 77,.copy 94 78]
def load : List (Op 98) := [.copy 64 96,.copy 65 94,.copy 66 93,.copy 67 78,.copy 68 77]
def store : List (Op 98) := [.copy 77 22,.copy 78 71,.clear 2,.pair 2 2 2]
def mergeCode : Code 98 := .seq (opsCode load) (.seq (StateMergeMachine.code.rename (low (by decide))) (opsCode store))
def active : Block 98 := .seq (DensePredictorMachine.code.rename (low (by decide))) (.branch 2 (.base (.pure .skip)) (.base (.pure mergeCode)))
def code : Block 98 := .seq (.base (.pure (opsCode prepare))) (.seq (.base (.pure (OrdinaryRoundMachine.guard.rename (low (by decide)))))
  (.branch 2 (.base (.pure (opsCode [.clear 2,.pair 2 2 2]))) active))

set_option maxRecDepth 16000 in
theorem merge_exec (z fresh : State G) (s : Store 98) (hn : s 96=Data.unary n) (h93 : s 93=edges z.1)
    (h94 : s 94=matrix z.2) (h77 : s 77=edges fresh.1) (h78 : s 78=matrix fresh.2) :
    ∃ t c, Exec mergeCode s t c ∧ c≤StateMergeMachine.budget n z.1.card fresh.1.card+22 ∧
      t 77=edges (StateMergeMachine.merge z fresh).1 ∧ t 78=matrix (StateMergeMachine.merge z fresh).2 ∧ t 2=Data.bit true := by
  let d := opsRun load s
  have hd : Exec (opsCode load) s d 11 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22,u71⟩ := StateMergeMachine.code_exec z fresh (d ∘ low (r:=76) (by decide))
    (by exact hn) (by exact h94) (by exact h93) (by exact h78) (by exact h77)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun store b
  have ht : Exec (opsCode store) b t 9 := opsCode_exec ..
  exact ⟨t,_,Exec.seq hd (Exec.seq hb ht),by omega,(congrFun r 22).trans u22,(congrFun r 71).trans u71,rfl⟩

set_option maxRecDepth 16000 in
theorem outside (j : Fin 98) (hj : 95≤j.val) : j∉code.writes := by
  have dec : ∀ j : Fin 98, 95≤j.val → j∉(opsCode prepare).writes ∧ j∉(opsCode [.clear 2,.pair 2 2 2] : Code 98).writes ∧
      j∉(OrdinaryRoundMachine.guard.rename (low (by decide))).writes ∧ j∉mergeCode.writes := by
    intro j hj
    have c : j=95 ∨ j=96 ∨ j=97 := by omega
    rcases c with rfl|rfl|rfl <;> decide
  have safe := frame DensePredictorMachine.code (by decide) j (by omega)
  simp only [code,active,Block.writes,RandomRAM.Block.writes,Code.writes,mem_union,not_or,notMem_empty]
  exact ⟨(dec j hj).1,(dec j hj).2.2.1,(dec j hj).2.1,safe,False.elim,(dec j hj).2.2.2⟩

set_option maxRecDepth 18000 in
theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (z : State G) (_hn : 2≤n)
    (cut cap i asks : ℕ) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 98) (_hs : Inputs z cut cap s),
    ∃ v : Result (State G), Traces (Schedule.advance DenseBlock.densePredictor cut (decode z)) h bits cap i (v.map decode) ∧
      i≤v.next ∧ v.cap≤cap+DenseBlockMachine.growth n (Phases.height (Phases.L n)) ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t := by
  obtain ⟨A,hA⟩ := DensePredictorMachine.code_exec caps
  obtain ⟨B,hB⟩ := StateMergeMachine.cost_poly
  refine ⟨A+B+4*X^2+13*(X^2+X)+5*X+100,?_⟩
  intro n G z hn cut cap i asks hc h bits s hs
  let d := opsRun prepare s
  have hd : Exec (opsCode prepare) s d 9 := opsCode_exec ..
  have din : OrdinaryRoundMachine.Inputs z cut cap (d ∘ low (by decide)) := ⟨hs.vertices,hs.pending,hs.direction,hs.allowance,hs.cutoff⟩
  obtain ⟨u,c,hu,hc',u2⟩ := OrdinaryRoundMachine.guard_exec z cut cap _ din
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  have b2 : b 2=Data.bit (decide (cut≤z.1.card ⌈/⌉ n)) := (congrFun r 2).trans u2
  have len := Partial.edge_count z.1
  have hD := (Partial.density_bounds z.1 (by omega : 0<n)).2.1
  by_cases ok : cut≤z.1.card ⌈/⌉ n
  · obtain ⟨v,law,hi,cv,f,l,hf,hl,ret⟩ := hA z.1 hn cap i asks hc h bits (b ∘ low (r:=93) (by decide))
      (by exact (hb.frame 76 (by decide)).trans hs.vertices) (by exact (hb.frame 77 (by decide)).trans hs.pending)
      (by exact (hb.frame 79 (by decide)).trans hs.allowance)
    obtain ⟨a,ha,r'⟩ := hf.rename _ (low_inj _) b rfl
    have ret' : DenseBlockMachine.Returned v (a ∘ low (by decide)) := r' ▸ ret
    let o := v.map (StateMergeMachine.merge z)
    have eq : (v.map decode).map (Preparation.merge (decode z))=o.map decode := by
      cases hx : v.value <;> simp [o,Result.map,hx,StateMergeMachine.decode_merge]
    have law' := @Traces.map _ _ _ _ _ _ _ _ _ _ law (Preparation.merge (decode z))
    rw [eq] at law'
    simp only [Schedule.advance,show (decode z).pending=z.1 from rfl,if_pos ok]
    have flag : b 2=Data.bit true := by simpa [ok] using b2
    refine ⟨o,@law',hi,cv,?_⟩
    cases hv : v.value with
    | none =>
      have nil2 : a 2=.nil := by simpa [hv,Data.bit] using ret'.flag
      have run := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hb i)) (BlockExec.branch_pair
        (a:=.base (.pure (opsCode [.clear 2,.pair 2 2 2]))) flag (BlockExec.seq ha (BlockExec.branch_nil (b:=.base (.pure mergeCode)) nil2 (.base (.pure (.skip a) _))))))
      exact ⟨a,_,run,by simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]; unfold WidthMachine.budget at hc'; omega,
        ret'.cap,by simpa [o,Result.map,hv,Data.bit] using nil2,by simp [o,Result.map,hv]⟩
    | some fresh =>
      have yes2 : a 2=Data.bit true := by simpa [hv] using ret'.flag
      obtain ⟨h77,h78⟩ := ret'.output fresh hv
      have keep (j : Fin 98) (hj : 93≤j.val) : a j=d j := (ha.frame j (frame _ _ _ hj)).trans
        (hb.frame j (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ j (by omega)))
      obtain ⟨t,p,ht,hp,t77,t78,t2⟩ := merge_exec z fresh a ((keep 96 (by decide)).trans hs.vertices)
        ((keep 93 (by decide)).trans hs.pending) ((keep 94 (by decide)).trans hs.direction) h77 h78
      have run := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hb i)) (BlockExec.branch_pair
        (a:=.base (.pure (opsCode [.clear 2,.pair 2 2 2]))) flag (BlockExec.seq ha (BlockExec.branch_pair (a:=.base (.pure .skip)) yes2 (.base (.pure ht _))))))
      have cb := hB z fresh
      refine ⟨t,_,run,by simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]; unfold WidthMachine.budget at hc'; omega,
        (ht.frame 79 (by decide)).trans ret'.cap,by simpa [o,Result.map,hv] using t2,?_⟩
      intro y hy; obtain rfl : StateMergeMachine.merge z fresh=y := by simpa [o,Result.map,hv] using hy
      exact ⟨t77,t78⟩
  · have flag : b 2=.nil := by simpa [ok,Data.bit] using b2
    let ops : List (Op 98) := [.clear 2,.pair 2 2 2]
    let t := opsRun ops b
    have ht : Exec (opsCode ops) b t 5 := opsCode_exec ..
    have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t i asks (1+9+(1+c+(1+5))) := BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hb i))
        (BlockExec.branch_nil flag (.base (.pure ht i))))
    simp only [Schedule.advance,show (decode z).pending=z.1 from rfl,if_neg ok]
    refine ⟨CallTrace.pure z cap i,@traces_pure _ _ _ _ _ _ _ _,le_rfl,Nat.le_add_right ..,t,_,run,?_,(hb.frame 79 (by decide)).trans hs.allowance,rfl,?_⟩
    · simp only [eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]; unfold WidthMachine.budget at hc'; omega
    · rintro y ⟨⟩; exact ⟨(hb.frame 77 (by decide)).trans hs.pending,(hb.frame 78 (by decide)).trans hs.direction⟩

end OptimalSorting.DenseRoundMachine
