import OptimalSorting.OrdinaryRoundMachine

namespace OptimalSorting.OrdinaryRoundMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def extra (n m D : ℕ) := WidthMachine.budget n m+5*D+PredictionMergeMachine.budget n m+64

theorem extra_poly : ∃ P : Polynomial ℕ, ∀ n m D, m≤n^2 → D≤n → extra n m D≤P.eval n := by
  let m : Polynomial ℕ := X^2
  let build := 4*X+15+m*(32*X+58)
  let combine : Polynomial ℕ := X*(X*(16*X+66+8)+12)+11+8
  let orient := 14*X*X+20*X+9+m*(13*X+50)+15
  refine ⟨4*m+13*(m+X)+30+5*X+(2*(build+combine)+orient+16)+64,?_⟩
  intro n k D hk hD
  simp only [extra,WidthMachine.budget,PredictionMergeMachine.budget,PredictionMergeMachine.buildBudget,
    PredictionMergeMachine.combineBudget,matrixScanBudget,OrderArcMachine.budget,build,combine,orient,m,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat]
  gcongr

theorem source_eq (z : State G) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) :
    let v := OrdinaryPredictorMachine.result z.1 h bits cap i
    (v.map OrdinaryPredictorMachine.decode).map (Preparation.merge (decode z)) = (v.map (update z)).map decode := by
  let v := OrdinaryPredictorMachine.result z.1 h bits cap i
  cases hx : v.value with
  | none => change ((v.map _).map _)=((v.map _).map _); simp [Result.map,hx]
  | some x =>
    change ((v.map _).map _)=((v.map _).map _)
    simp only [Result.map,hx,Option.map_some]
    rw [decode_update z x (OrdinaryPredictorMachine.output_spec z.1 h bits cap i x hx).1]

set_option maxRecDepth 20000 in
theorem code_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (z : State G)
    (cut cap i asks : ℕ) (_hc : cap≤caps.eval n) (h : Hidden G) (bits : ℕ → Bool) (s : Store 81) (_hs : Inputs z cut cap s),
    let v := result z cut cap i h bits
    Traces (Preparation.step cut (decode z)) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t v.next (asks+v.queries) c ∧ c≤P.eval n ∧ Returned v t ∧ t 76=s 76 ∧ t 80=s 80 := by
  obtain ⟨A,hA⟩ := OrdinaryPredictorMachine.code_exec caps
  obtain ⟨B,hB⟩ := extra_poly
  refine ⟨A+B,?_⟩
  intro n G z cut cap i asks hc h bits s hs
  let D := z.1.card ⌈/⌉ n
  have hD : D≤n := by
    by_cases hn : 0<n
    · exact (Partial.density_bounds z.1 hn).2.1
    · simp [D,show n=0 by omega]
  have overhead := hB n z.1.card D (Partial.edge_count _) hD
  obtain ⟨g,k,hg,hk,g2⟩ := guard_exec z cut cap s hs
  have g76 := hg.frame 76 (by decide)
  have g77 := hg.frame 77 (by decide)
  have g78 := hg.frame 78 (by decide)
  have g79 := hg.frame 79 (by decide)
  have g80 := hg.frame 80 (by decide)
  by_cases active : cut≤D
  · let d := opsRun install g
    have hd : Exec (opsCode install) g d 5 := opsCode_exec ..
    have hin : d 74=SampledCoarseMachine.input (edgeList z.1) cap := by
      simp [d,install,opsRun,Op.apply,g76,g77,g79,hs.vertices,hs.pending,hs.allowance,DenseNodeMachine.edges_eq,SampledCoarseMachine.input]
    obtain ⟨hl,hi,u,c,hu,hc',ret⟩ := hA z.1 h bits cap i asks hc (d ∘ low (r:=75) (by decide)) (by exact hin)
    obtain ⟨f,hf,r⟩ := hu.rename _ (low_inj _) d rfl
    have saved (j : Fin 81) (hj : 75≤j.val) : f j=d j := hf.frame j (by
      rw [Block.rename_writes]; intro hm; obtain ⟨v,_,eq⟩ := mem_image.mp hm
      have hv := v.isLt; have he := congrArg Fin.val eq; change v.val=j.val at he; omega)
    have ret' : OrdinaryPredictorMachine.Returned (OrdinaryPredictorMachine.result z.1 h bits cap i) (f ∘ low (by decide)) := r ▸ ret
    obtain ⟨t,l,ht,hl',tr⟩ := finish_exec z h bits cap i f ((saved 76 (by decide)).trans (g76.trans hs.vertices))
      ((saved 77 (by decide)).trans (g77.trans hs.pending)) ((saved 78 (by decide)).trans (g78.trans hs.direction)) ret'
    have law := @Traces.map _ _ _ _ _ _ _ _ _ _ hl (Preparation.merge (decode z))
    rw [source_eq] at law
    have run := BlockExec.seq (.base (.pure hg i)) (BlockExec.branch_pair (a:=.base (.pure (opsCode skipOps)))
      (by simpa [D,active,Data.bit] using g2) (BlockExec.seq (.base (.pure hd i)) (BlockExec.seq hf (.base (.pure ht _)))))
    simp only [Preparation.step,show (decode z).pending=z.1 from rfl,result,if_pos (show cut≤z.1.card ⌈/⌉ n from active)]
    refine ⟨@law,hi,t,_,run,?_,tr,?_,?_⟩
    · simp only [eval_add]; unfold extra at overhead; dsimp only [D] at *; omega
    · exact (ht.frame 76 (by decide)).trans ((saved 76 (by decide)).trans g76)
    · exact (ht.frame 80 (by decide)).trans ((saved 80 (by decide)).trans g80)
  · let t := opsRun skipOps g
    have ht : Exec (opsCode skipOps) g t 5 := opsCode_exec ..
    have run : BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 code
        s i asks t i asks (1+k+(1+5)) := BlockExec.seq (.base (.pure hg i)) (BlockExec.branch_nil
      (by simpa [D,active,Data.bit] using g2) (.base (.pure ht i)))
    simp only [Preparation.step,show (decode z).pending=z.1 from rfl,result,if_neg (show ¬cut≤z.1.card ⌈/⌉ n from active)]
    refine ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,t,_,run,?_,⟨g79.trans hs.allowance,rfl,?_⟩,g76,g80⟩
    · simp only [eval_add]; unfold extra at overhead; dsimp only [D] at *; omega
    · rintro y ⟨⟩; exact ⟨g77.trans hs.pending,g78.trans hs.direction⟩

theorem cap_bound (z : State G) (cut cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool) :
    (result z cut cap i h bits).cap≤cap+OrdinaryPredictorMachine.growth n := by
  unfold result; split
  · exact OrdinaryPredictorMachine.cap_bound z.1 h bits cap i
  · exact Nat.le_add_right ..

end OptimalSorting.OrdinaryRoundMachine
