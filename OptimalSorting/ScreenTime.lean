import OptimalSorting.ReportPrefixRAM
import OptimalSorting.ScreenedPairRAM

namespace OptimalSorting.ScreenTime
open Polynomial GeneralizedSorting GeneralizedSorting.Machine OrdinaryPrefixMachine

private def HasPolynomial (f : ℕ → ℕ) : Prop := ∃ P : Polynomial ℕ, ∀ x, P.eval x = f x

private theorem constant (c : ℕ) : HasPolynomial (fun _ => c) := ⟨C c,fun _ => eval_C⟩
private theorem variable_poly : HasPolynomial (fun x => x) := ⟨X,fun _ => eval_X⟩
private theorem sum_poly {f g : ℕ → ℕ} (hf : HasPolynomial f) (hg : HasPolynomial g) :
    HasPolynomial (fun x => f x+g x) := by
  obtain ⟨P,hp⟩ := hf; obtain ⟨Q,hq⟩ := hg
  exact ⟨P+Q,fun x => by rw [eval_add,hp,hq]⟩
private theorem mul_poly {f g : ℕ → ℕ} (hf : HasPolynomial f) (hg : HasPolynomial g) :
    HasPolynomial (fun x => f x*g x) := by
  obtain ⟨P,hp⟩ := hf; obtain ⟨Q,hq⟩ := hg
  exact ⟨P*Q,fun x => by rw [eval_mul,hp,hq]⟩
private theorem pow_poly {f : ℕ → ℕ} (k : ℕ) (hf : HasPolynomial f) :
    HasPolynomial (fun x => (f x)^k) := by
  obtain ⟨P,hp⟩ := hf; exact ⟨P^k,fun x => by rw [eval_pow,hp]⟩

local macro "poly_expr" : tactic => `(tactic|
  with_reducible (repeat' first | assumption | exact variable_poly | exact constant _ | apply sum_poly | apply mul_poly | apply pow_poly))

private theorem vector_poly {d k cap : ℕ → ℕ} (hd : HasPolynomial d) (hk : HasPolynomial k) (hc : HasPolynomial cap) :
    HasPolynomial (fun x => VectorMachine.budget (d x) (k x) (cap x)) := by
  unfold VectorMachine.budget VectorMachine.unitCost UniformDrawMachine.budget UniformDrawMachine.trialBound
  poly_expr

private theorem col_poly {n m D k cap : ℕ → ℕ} (hn : HasPolynomial n) (hm : HasPolynomial m) (hD : HasPolynomial D)
    (hk : HasPolynomial k) (hc : HasPolynomial cap) :
    HasPolynomial (fun x => PairDrawMachine.columnCost (n x) (m x) (D x) (k x) (cap x)) := by
  unfold PairDrawMachine.columnCost SampledColumnsMachine.budget ActiveColumnsMachine.budget
    ColumnSamplerMachine.budget ColumnSamplerMachine.unitCost
  have hv : HasPolynomial (fun x => VectorMachine.budget (D x) (k x) (cap x + m x*k x)) :=
    vector_poly hD hk (sum_poly hc (mul_poly hm hk))
  dsimp only
  poly_expr

private theorem wit_poly {n D N cap : ℕ → ℕ} (hn : HasPolynomial n) (hD : HasPolynomial D)
    (hN : HasPolynomial N) (hc : HasPolynomial cap) :
    HasPolynomial (fun x => PairDrawMachine.witnessCost (n x) (D x) (N x) (cap x)) := by
  unfold PairDrawMachine.witnessCost WitnessMachine.budget WitnessMachine.setupCost ThresholdMachine.scaledCost
  have hv : HasPolynomial (fun x => VectorMachine.budget (2*n x*D x) (N x) (cap x)) :=
    vector_poly (mul_poly (mul_poly (constant 2) hn) hD) hN hc
  poly_expr

private theorem sampling_poly {n m D k l N cap : ℕ → ℕ} (hn : HasPolynomial n) (hm : HasPolynomial m) (hD : HasPolynomial D)
    (hk : HasPolynomial k) (hl : HasPolynomial l) (hN : HasPolynomial N) (hc : HasPolynomial cap) :
    HasPolynomial (fun x => PairSampling.costBound (n x) (m x) (D x) (k x) (l x) (N x) (cap x)) := by
  unfold PairSampling.costBound SamplerPairMachine.joinCost
  with_reducible (repeat' first | assumption | apply col_poly | apply wit_poly | apply sum_poly | apply mul_poly | exact constant _)

private theorem prefix_poly : HasPolynomial (fun x => budget x x x x x x x x) := by
  unfold budget OrdinaryMachine.budget OrdinaryMachine.oneBudget ColumnTestMachine.budget
    ColumnTableMachine.budget DropKeyMachine.budget TallyMachine.rawBudget ThresholdMachine.testCost ThresholdMachine.scaledCost
  have hs := sampling_poly variable_poly variable_poly variable_poly variable_poly variable_poly variable_poly variable_poly
  poly_expr

theorem coarse_fuel (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m cap,
    m≤n^2 → cap≤caps.eval n → SampledCoarseMachine.runBudget n m cap ≤ P.eval n := by
  have hc : HasPolynomial (fun x => caps.eval x) := ⟨caps,fun _ => rfl⟩
  have he : HasPolynomial (fun x => SampledCoarseMachine.runBudget x (x^2) (caps.eval x)) := by
    unfold SampledCoarseMachine.runBudget CoarseCountMachine.budget SampledCoarseMachine.budget
      VectorMachine.budget VectorMachine.unitCost UniformDrawMachine.budget UniformDrawMachine.trialBound CoarseSplitMachine.budget
      QueryListMachine.budget QueryRAM.allQueryBudget QueryRAM.knowledgeQueryBudget CoarseSplitMachine.prepareBudget WidthMachine.budget
      OrderArcMachine.budget SplitMachine.budget SplitMachine.sideBudget CopyTable.budget PositionMachine.copyBudget
    simp only [CoarseCountMachine.count_eq]
    poly_expr
  obtain ⟨P,hP⟩ := he
  refine ⟨P,?_⟩
  intro n m cap hm hcap
  rw [hP]
  dsimp only
  unfold SampledCoarseMachine.runBudget CoarseCountMachine.budget SampledCoarseMachine.budget
      VectorMachine.budget VectorMachine.unitCost UniformDrawMachine.budget UniformDrawMachine.trialBound CoarseSplitMachine.budget
      QueryListMachine.budget QueryRAM.allQueryBudget QueryRAM.knowledgeQueryBudget CoarseSplitMachine.prepareBudget WidthMachine.budget
      OrderArcMachine.budget SplitMachine.budget SplitMachine.sideBudget CopyTable.budget PositionMachine.copyBudget
  gcongr

private theorem vector_mono {D D' k k' cap cap' : ℕ} (hD : D ≤ D') (hk : k ≤ k') (hc : cap ≤ cap') :
    VectorMachine.budget D k cap ≤ VectorMachine.budget D' k' cap' := by
  unfold VectorMachine.budget VectorMachine.unitCost UniformDrawMachine.budget UniformDrawMachine.trialBound; gcongr

private theorem col_mono {n m d k cap n' m' d' k' cap' : ℕ} (hn : n≤n') (hm : m≤m') (hd : d≤d') (hk : k≤k')
    (hc : cap≤cap') : PairDrawMachine.columnCost n m d k cap ≤ PairDrawMachine.columnCost n' m' d' k' cap' := by
  unfold PairDrawMachine.columnCost SampledColumnsMachine.budget ActiveColumnsMachine.budget
    ColumnSamplerMachine.budget ColumnSamplerMachine.unitCost
  dsimp only
  have hv := vector_mono hd hk (Nat.add_le_add hc (Nat.mul_le_mul hm hk))
  gcongr

private theorem wit_mono {n d N cap n' d' N' cap' : ℕ} (hn : n≤n') (hd : d≤d') (hN : N≤N')
    (hc : cap≤cap') : PairDrawMachine.witnessCost n d N cap ≤ PairDrawMachine.witnessCost n' d' N' cap' := by
  unfold PairDrawMachine.witnessCost WitnessMachine.budget WitnessMachine.setupCost ThresholdMachine.scaledCost
  have hv := vector_mono (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hd) hN hc
  gcongr

private theorem sampler_mono {n m d k l N cap n' m' d' k' l' N' cap' : ℕ} (hn : n≤n') (hm : m≤m')
    (hd : d≤d') (hk : k≤k') (hl : l≤l') (hN : N≤N') (hc : cap≤cap') :
    PairSampling.costBound n m d k l N cap ≤ PairSampling.costBound n' m' d' k' l' N' cap' := by
  unfold PairSampling.costBound SamplerPairMachine.joinCost
  have col {i j : ℕ} (h : i≤j) := col_mono hn hm hd hk h
  have wit {i j : ℕ} (h : i≤j) := wit_mono hn hd hN h
  have hscreen := col_mono hn hm hd hl hc
  with_reducible (repeat' first | assumption | apply col | apply wit | apply Nat.add_le_add | apply Nat.mul_le_mul | exact le_rfl)

/-- One polynomial bounds the ordinary prefix's bit cost whenever the public
dimensions, rejection cap and incoming heap size are bounded by u. -/
theorem uniform_polynomial : ∃ P : Polynomial ℕ, ∀ u n m D k l N t cap (heap : HeapState 49),
    n≤u → m≤u → D≤u → k≤u → l≤u → N≤u → t≤u → cap≤u → heap.heap.length≤u →
    let b := budget n m D k l N t cap
    RAM.weightedInstructionBudget (RAM.wordWidth (block.compilationBound heap b)) (8*b) ≤ P.eval u := by
  obtain ⟨Q,hQ⟩ := prefix_poly
  refine ⟨8*Q*(X+8*Q+C block.codeSize+53),?_⟩
  intro u n m D k l N t cap heap hn hm hD hk hl hN ht hc hheap
  have hs := sampler_mono hn hm hD hk hl hN hc
  have hbd : budget n m D k l N t cap ≤ budget u u u u u u u u := by
    unfold budget OrdinaryMachine.budget OrdinaryMachine.oneBudget ColumnTestMachine.budget
      ColumnTableMachine.budget DropKeyMachine.budget TallyMachine.rawBudget ThresholdMachine.testCost ThresholdMachine.scaledCost
    gcongr
  apply (weighted_budget heap n m D k l N t cap).trans
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_ofNat,hQ]
  gcongr

private theorem seed_prefix_poly : HasPolynomial (fun x => SeedPrefixMachine.budget x x x x x x x) := by
  unfold SeedPrefixMachine.budget SeedScreenMachine.budget SeedScreenMachine.oneBudget SeedColumnMachine.budget
    SeedColumnMachine.anchorCost SeedMarkMachine.markCost DropKeyMachine.budget ColumnTableMachine.budget
  have hs := sampling_poly variable_poly variable_poly variable_poly variable_poly
    (sum_poly variable_poly (constant 1)) variable_poly variable_poly
  poly_expr

/-- Bit time for sampling both passes and applying the anchors and row marks. -/
theorem seed_uniform_polynomial : ∃ P : Polynomial ℕ, ∀ u n m D k l N cap (heap : HeapState 49),
    n≤u → m≤u → D≤u → k≤u → l≤u → N≤u → cap≤u → heap.heap.length≤u →
    let b := SeedPrefixMachine.budget n m D k l N cap
    RAM.weightedInstructionBudget (RAM.wordWidth (SeedPrefixMachine.block.compilationBound heap b)) (8*b) ≤ P.eval u := by
  obtain ⟨Q,hQ⟩ := seed_prefix_poly
  refine ⟨8*Q*(X+8*Q+C SeedPrefixMachine.block.codeSize+53),?_⟩
  intro u n m D k l N cap heap hn hm hD hk hl hN hc hheap
  have hs := sampler_mono hn hm hD hk (Nat.add_le_add_right hl 1) hN hc
  have hbd : SeedPrefixMachine.budget n m D k l N cap ≤ SeedPrefixMachine.budget u u u u u u u := by
    unfold SeedPrefixMachine.budget SeedScreenMachine.budget SeedScreenMachine.oneBudget SeedColumnMachine.budget
      SeedColumnMachine.anchorCost SeedMarkMachine.markCost DropKeyMachine.budget ColumnTableMachine.budget
    gcongr
  apply (SeedPrefixMachine.weighted_budget heap n m D k l N cap).trans
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_ofNat,hQ]
  gcongr

theorem stage_input (heapLimit : Polynomial ℕ) : ∃ input : Polynomial ℕ, ∀ n,
    input.eval n = n+32+n^2+DrawWork.sampleLimit n+heapLimit.eval n+DrawWork.bitLimit n := by
  obtain ⟨T,hT⟩ := DrawWork.bitLimit_polynomial
  let x : Polynomial ℕ := X
  let seed := (32*512^2*28)*(2*(x+1))^14*(x+2)
  let H := 1+x+x^2+2*x+2*x^2+2240*x*(x+2)+C PairParameters.flagDraws+seed
  let input := x+32+x^2+H+heapLimit+T
  refine ⟨input,?_⟩
  intro n
  have hH : H.eval n = DrawWork.sampleLimit n := by
    simp only [H,seed,x,DrawWork.sampleLimit,DrawWork.seedLimit,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_ofNat]
  simp only [input,x,eval_add,eval_X,eval_pow,eval_ofNat,hH,hT]

/-- Substitution of the parameters used by every ordinary stage in Section 6.
The incoming heap can have any fixed polynomial size in the graph order. -/
theorem stage_polynomial (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j cap (heap : HeapState 49),
    m ≤ n^2 → D ≤ n → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let k := PairParameters.maskDraws n D t
    let N := PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))
    let b := budget n m D k PairParameters.flagDraws N t cap
    RAM.weightedInstructionBudget (RAM.wordWidth (block.compilationBound heap b)) (8*b) ≤ P.eval n := by
  obtain ⟨P,hP⟩ := uniform_polynomial
  obtain ⟨input,hinput⟩ := stage_input heapLimit
  refine ⟨P.comp input,?_⟩
  intro n m D j cap heap hm hD hheap hcap
  have hu := hinput n
  have hdraws : DrawWork.drawLimit n ≤ DrawWork.bitLimit n :=
    Nat.le_mul_of_pos_right _ (by omega)
  let t := D/PairParameters.ordinaryDivisor
  have ht : t≤n := (Nat.div_le_self ..).trans hD
  obtain ⟨_,_,hk,hN,_,hl⟩ := DrawWork.input_limits hD t (PairParameters.denominator D (Partial.rateExponent j))
  rw [eval_comp]
  have hsize : DrawWork.sampleLimit n ≤ input.eval n := by omega
  exact hP (input.eval n) n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
    (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t cap heap
    (by omega) (by omega) (by omega) (hk.trans hsize) (hl.trans hsize) (hN.trans hsize)
    (by omega) (by omega) (by omega)

/-- The actual dense filter parameters of Section 6 satisfy the seeded prefix bound. -/
theorem seed_stage_polynomial (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D M cap (heap : HeapState 49),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let k := PairParameters.maskDraws n D (PairParameters.seedQuota D M)
    let b := SeedPrefixMachine.budget n m D k (PairParameters.seedDraws n M) (2*n) cap
    RAM.weightedInstructionBudget (RAM.wordWidth (SeedPrefixMachine.block.compilationBound heap b)) (8*b) ≤ P.eval n := by
  obtain ⟨P,hP⟩ := seed_uniform_polynomial
  obtain ⟨input,hinput⟩ := stage_input heapLimit
  refine ⟨P.comp input,?_⟩
  intro n m D M cap heap hm hD hM hheap hcap
  have hu := hinput n
  have hdraws : DrawWork.drawLimit n ≤ DrawWork.bitLimit n := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨_,_,hk,_,hN,_⟩ := DrawWork.input_limits hD (PairParameters.seedQuota D M) 1
  have hpow := Nat.pow_le_pow_left hM 2
  rw [← pow_mul] at hpow
  have hl : PairParameters.seedDraws n M ≤ DrawWork.seedLimit n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (DrawWork.L_upper n)
  have hl' : DrawWork.seedLimit n ≤ DrawWork.sampleLimit n := Nat.le_add_left ..
  rw [eval_comp]
  apply hP <;> omega

private theorem witness_poly : HasPolynomial (fun x => WitnessFilterMachine.passBudget x x x x x x) := by
  unfold WitnessFilterMachine.passBudget WitnessFilterMachine.budget WitnessFilterMachine.oneCost WitnessStepMachine.budget
    WitnessStepMachine.markBudget WitnessProbeMachine.budget MaskTapeMachine.budget ColumnTestMachine.budget
    ColumnTableMachine.budget TallyMachine.rawBudget ThresholdMachine.testCost ThresholdMachine.scaledCost
  poly_expr

private theorem witness_mono {n m D t k N u : ℕ} (hn : n≤u) (hm : m≤u) (hD : D≤u) (ht : t≤u) (hk : k≤u) (hN : N≤u) :
    WitnessFilterMachine.passBudget n m D t k N ≤ WitnessFilterMachine.passBudget u u u u u u := by
  unfold WitnessFilterMachine.passBudget WitnessFilterMachine.budget WitnessFilterMachine.oneCost WitnessStepMachine.budget
    WitnessStepMachine.markBudget WitnessProbeMachine.budget MaskTapeMachine.budget ColumnTestMachine.budget
    ColumnTableMachine.budget TallyMachine.rawBudget ThresholdMachine.testCost ThresholdMachine.scaledCost
  gcongr

private theorem screen_mono (seed : Bool) {n m D k l N t cap u : ℕ} (hn : n≤u) (hm : m≤u) (hD : D≤u)
    (hk : k≤u) (hl : l≤u) (hN : N≤u) (ht : t≤u) (hc : cap≤u) :
    FirstWitnessMachine.screenBudget n m D k l N t cap seed ≤ FirstWitnessMachine.screenBudget u u u u u u u u seed := by
  cases seed with
  | false =>
    have hs := sampler_mono hn hm hD hk hl hN hc
    change budget n m D k l N t cap ≤ budget u u u u u u u u
    unfold budget OrdinaryMachine.budget OrdinaryMachine.oneBudget ColumnTestMachine.budget
      ColumnTableMachine.budget DropKeyMachine.budget TallyMachine.rawBudget ThresholdMachine.testCost ThresholdMachine.scaledCost
    gcongr
  | true =>
    have hs := sampler_mono hn hm hD hk (Nat.add_le_add_right hl 1) hN hc
    change SeedPrefixMachine.budget n m D k l N cap ≤ SeedPrefixMachine.budget u u u u u u u
    unfold SeedPrefixMachine.budget SeedScreenMachine.budget SeedScreenMachine.oneBudget
      SeedColumnMachine.budget SeedColumnMachine.anchorCost SeedMarkMachine.markCost DropKeyMachine.budget ColumnTableMachine.budget
    gcongr

private abbrev StageCost := Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

private def FuelBound (cost : StageCost) (seed : Bool) :=
  ∃ P : Polynomial ℕ, ∀ u n m D k l N t threshold cap, n≤u → m≤u → D≤u → k≤u → l≤u → N≤u → t≤u → threshold≤u → cap≤u →
    cost seed n m D k l N t threshold cap ≤ P.eval u

private theorem cross_fuel (seed : Bool) : FuelBound CrossPrefixMachine.budget seed := by
  have pre : HasPolynomial (fun x => FirstWitnessMachine.screenBudget x x x x x x x x seed) := by
    cases seed with
    | false => exact prefix_poly
    | true => exact seed_prefix_poly
  have cross : HasPolynomial (fun x => OrderedCrossMachine.budget x x x) := by
    unfold OrderedCrossMachine.budget SearchOrderMachine.budget SearchOrderMachine.enumCost SearchOrderMachine.buildCost
      SearchOrderMachine.idBound PrecedenceMatrixMachine.columnCost PredecessorColumnMachine.oneCost CrossTableMachine.budget CrossTableMachine.prepBudget WitnessIndexMask.budget ActiveColumnsMachine.budget
      CrossTableMachine.oneCost RowScanMachine.budget RowScanMachine.rowBudget PhysicalCellMachine.scanBudget
    dsimp only
    poly_expr
  obtain ⟨Q,hQ⟩ := sum_poly (sum_poly (sum_poly (sum_poly pre witness_poly) (constant 32)) cross) (constant 30)
  refine ⟨Q,?_⟩
  intro u n m D k l N t threshold cap hn hm hD hk hl hN ht hth hc
  have hcross : OrderedCrossMachine.budget n m N ≤ OrderedCrossMachine.budget u u u := by
    unfold OrderedCrossMachine.budget SearchOrderMachine.budget SearchOrderMachine.enumCost SearchOrderMachine.buildCost
      SearchOrderMachine.idBound PrecedenceMatrixMachine.columnCost PredecessorColumnMachine.oneCost CrossTableMachine.budget CrossTableMachine.prepBudget WitnessIndexMask.budget ActiveColumnsMachine.budget
      CrossTableMachine.oneCost RowScanMachine.budget RowScanMachine.rowBudget PhysicalCellMachine.scanBudget
    dsimp only; gcongr
  rw [hQ]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
    (screen_mono seed hn hm hD hk hl hN ht hc) (witness_mono hn hm hD hth hk hN)) 32) hcross) 30

private theorem raw_fuel (seed : Bool) : FuelBound RawPrefixMachine.budget seed := by
  obtain ⟨Q,hQ⟩ := cross_fuel seed
  have raw : HasPolynomial (fun x => RawTraversalMachine.budget x x (2*x) x) := by
    unfold RawTraversalMachine.budget RawTraversalMachine.unitCost TraversalStepMachine.testCost TraversalStepMachine.learnCost
      UntouchedRowsMachine.budget ColumnTableMachine.budget RowScanMachine.budget RowScanMachine.rowBudget
      PhysicalCellMachine.scanBudget TraversalStepMachine.B
    dsimp only
    poly_expr
  obtain ⟨F,hF⟩ := raw
  refine ⟨Q+F+C 38,?_⟩
  intro u n m D k l N t threshold cap hn hm hD hk hl hN ht hth hc
  have hmono : RawTraversalMachine.budget n m (2*t) N ≤ RawTraversalMachine.budget u u (2*u) u := by
    unfold RawTraversalMachine.budget RawTraversalMachine.unitCost TraversalStepMachine.testCost TraversalStepMachine.learnCost
      UntouchedRowsMachine.budget ColumnTableMachine.budget RowScanMachine.budget RowScanMachine.rowBudget
      PhysicalCellMachine.scanBudget TraversalStepMachine.B
    dsimp only; gcongr
  simp only [eval_add,eval_C,hF,RawPrefixMachine.budget]
  exact Nat.add_le_add_right (Nat.add_le_add (hQ _ _ _ _ _ _ _ _ _ _ hn hm hD hk hl hN ht hth hc) hmono) _

private theorem report_fuel (seed : Bool) : FuelBound ReportPrefixMachine.budget seed := by
  obtain ⟨Q,hQ⟩ := raw_fuel seed
  have replay : HasPolynomial (fun x => ReplayReportMachine.callBudget x x x (2*x)) := by
    unfold ReplayReportMachine.callBudget ReplayReportMachine.matrixCost ReplayReportMachine.prepareCost
      SearchOrderMachine.matrixCost SearchOrderMachine.enumCost SearchOrderMachine.buildCost SearchOrderMachine.idBound
      PrecedenceMatrixMachine.columnCost PredecessorColumnMachine.oneCost CanonicalReplayMachine.budget CanonicalReplayMachine.unitCost
      CanonicalPickMachine.budget CanonicalMasksMachine.unitCost ReplayStepMachine.selectCost TraversalStepMachine.learnCost
      TraversalStepMachine.testCost UntouchedRowsMachine.budget ColumnTableMachine.budget RowScanMachine.budget RowScanMachine.rowBudget
      PhysicalCellMachine.scanBudget TraversalStepMachine.B
    dsimp only; poly_expr
  obtain ⟨F,hF⟩ := replay
  refine ⟨Q+F+C 51,?_⟩
  intro u n m D k l N t threshold cap hn hm hD hk hl hN ht hth hc
  have hmono : ReplayReportMachine.callBudget n m N (2*t) ≤ ReplayReportMachine.callBudget u u u (2*u) := by
    unfold ReplayReportMachine.callBudget ReplayReportMachine.matrixCost ReplayReportMachine.prepareCost
      SearchOrderMachine.matrixCost SearchOrderMachine.enumCost SearchOrderMachine.buildCost SearchOrderMachine.idBound
      PrecedenceMatrixMachine.columnCost PredecessorColumnMachine.oneCost CanonicalReplayMachine.budget CanonicalReplayMachine.unitCost
      CanonicalPickMachine.budget CanonicalMasksMachine.unitCost ReplayStepMachine.selectCost TraversalStepMachine.learnCost
      TraversalStepMachine.testCost UntouchedRowsMachine.budget ColumnTableMachine.budget RowScanMachine.budget RowScanMachine.rowBudget
      PhysicalCellMachine.scanBudget TraversalStepMachine.B
    dsimp only; gcongr
  simp only [eval_add,eval_C,hF,ReportPrefixMachine.budget]
  exact Nat.add_le_add_right (Nat.add_le_add (hQ _ _ _ _ _ _ _ _ _ _ hn hm hD hk hl hN ht hth hc) hmono) _

private theorem pair_fuel (seed : Bool) : FuelBound ScreenedPairMachine.budget seed := by
  obtain ⟨Q,hQ⟩ := report_fuel seed
  have remCost : HasPolynomial (fun x => RemainderMachine.budget x x x) := by
    unfold RemainderMachine.budget RemainderCellMachine.budget RemainderCellMachine.quotaCost
      QuotaGroupsMachine.budget QuotaGroupsMachine.unitCost QuotaPartitionMachine.budget UntouchedRowsMachine.budget
      ColumnTableMachine.budget TraversalStepMachine.B
    dsimp only; poly_expr
  obtain ⟨F,hF⟩ := remCost
  refine ⟨C 2*Q+C 2*F+C 300,?_⟩
  intro u n m D k l N t threshold cap hn hm hD hk hl hN ht hth hc
  have hpre := hQ _ _ _ _ _ _ _ _ _ _ hn hm hD hk hl hN ht hth hc
  have hrem : RemainderMachine.budget n m N ≤ RemainderMachine.budget u u u := by
    unfold RemainderMachine.budget RemainderCellMachine.budget RemainderCellMachine.quotaCost
      QuotaGroupsMachine.budget QuotaGroupsMachine.unitCost QuotaPartitionMachine.budget UntouchedRowsMachine.budget
      ColumnTableMachine.budget TraversalStepMachine.B
    dsimp only; gcongr
  unfold ReportPrefixMachine.budget RawPrefixMachine.budget CrossPrefixMachine.budget FirstWitnessMachine.budget at hpre
  simp only [eval_add,eval_mul,eval_C,hF,ScreenedPairMachine.budget,PairedPassMachine.budget,
    MaskedPassMachine.budget,SearchPassMachine.budget,CompletedReportMachine.budget]
  omega

theorem pair_dimension_bound (seed : Bool) : ∃ P : Polynomial ℕ, ∀ u n m D k l N t threshold cap,
    n≤u → m≤u → D≤u → k≤u → l≤u → N≤u → t≤u → threshold≤u → cap≤u →
    ScreenedPairMachine.budget seed n m D k l N t threshold cap ≤ P.eval u := pair_fuel seed

private theorem word_uniform {r : ℕ} (cost : StageCost) (code : Bool → QueryRAM.Block r) (seed : Bool) (hf : FuelBound cost seed) :
    ∃ P : Polynomial ℕ, ∀ u n m D k l N t threshold cap (heap : HeapState r),
    n≤u → m≤u → D≤u → k≤u → l≤u → N≤u → t≤u → threshold≤u → cap≤u → heap.heap.length≤u →
    let b := cost seed n m D k l N t threshold cap
    RAM.weightedInstructionBudget (RAM.wordWidth ((code seed).compilationBound heap b)) (8*b) ≤ P.eval u := by
  obtain ⟨Q,hQ⟩ := hf
  refine ⟨8*Q*(X+8*Q+C ((code seed).codeSize+r+4)),?_⟩
  intro u n m D k l N t threshold cap heap hn hm hD hk hl hN ht hth hc hheap
  let b := cost seed n m D k l N t threshold cap
  have hb := hQ _ _ _ _ _ _ _ _ _ _ hn hm hD hk hl hN ht hth hc
  have hw : RAM.weightedInstructionBudget (RAM.wordWidth ((code seed).compilationBound heap b)) (8*b) ≤
      8*b*(heap.heap.length+8*b+((code seed).codeSize+r+4)) := by
    unfold RAM.weightedInstructionBudget RAM.wordWidth; apply Nat.mul_le_mul_left
    have hh := Nat.log2_le_self ((code seed).compilationBound heap b)
    dsimp only [QueryRAM.Block.compilationBound] at hh ⊢; omega
  apply hw.trans
  simp only [eval_mul,eval_add,eval_X,eval_C,eval_ofNat]; gcongr

private theorem stage_time {r : ℕ} (cost : StageCost) (block : Bool → QueryRAM.Block r) (bounded : ∀ seed, FuelBound cost seed) (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j q M cap (heap : HeapState r),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let s := PairParameters.seedQuota D M
    let ow := cost false n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
      (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t t cap
    let sw := cost true n m D (PairParameters.maskDraws n D s) (PairParameters.seedDraws n M)
      (2*n) (D/(128*q)) s cap
    let code := block
    RAM.weightedInstructionBudget (RAM.wordWidth ((code false).compilationBound heap ow)) (8*ow) ≤ P.eval n ∧
    RAM.weightedInstructionBudget (RAM.wordWidth ((code true).compilationBound heap sw)) (8*sw) ≤ P.eval n := by
  obtain ⟨O,hO⟩ := word_uniform cost block false (bounded false)
  obtain ⟨S,hS⟩ := word_uniform cost block true (bounded true)
  obtain ⟨input,hinput⟩ := stage_input heapLimit
  refine ⟨(O+S).comp input,?_⟩
  intro n m D j q M cap heap hm hD hM hheap hcap
  have hu := hinput n
  have hdraws : DrawWork.drawLimit n ≤ DrawWork.bitLimit n := Nat.le_mul_of_pos_right _ (by omega)
  let t := D/PairParameters.ordinaryDivisor
  let s := PairParameters.seedQuota D M
  have ht : t≤n := (Nat.div_le_self ..).trans hD
  have hs : s≤n := (Nat.div_le_self ..).trans hD
  have hq : D/(128*q)≤n := (Nat.div_le_self ..).trans hD
  obtain ⟨_,_,hk,hN,_,hl⟩ := DrawWork.input_limits hD t (PairParameters.denominator D (Partial.rateExponent j))
  obtain ⟨_,_,hk',_,hN',_⟩ := DrawWork.input_limits hD s 1
  have hpow := Nat.pow_le_pow_left hM 2
  rw [← pow_mul] at hpow
  have hl' : PairParameters.seedDraws n M ≤ DrawWork.seedLimit n :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow) (DrawWork.L_upper n)
  have hseed : DrawWork.seedLimit n ≤ DrawWork.sampleLimit n := Nat.le_add_left ..
  dsimp only [t] at hk
  dsimp only [s] at hk'
  rw [eval_comp,eval_add]
  constructor
  · apply le_trans _ (Nat.le_add_right (O.eval _) _)
    apply hO <;> omega
  · apply le_trans _ (Nat.le_add_left (S.eval _) _)
    apply hS <;> omega

/-- A single polynomial bounds both Section 6 schedules from the incoming
split tables through topological ordering of the first search's candidate columns. -/
theorem cross_stages (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j q M cap (heap : HeapState 49),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let s := PairParameters.seedQuota D M
    let ow := CrossPrefixMachine.budget false n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
      (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t t cap
    let sw := CrossPrefixMachine.budget true n m D (PairParameters.maskDraws n D s) (PairParameters.seedDraws n M)
      (2*n) (D/(128*q)) s cap
    let code := fun seed => CrossPrefixMachine.code seed
    RAM.weightedInstructionBudget (RAM.wordWidth ((code false).compilationBound heap ow)) (8*ow) ≤ P.eval n ∧
    RAM.weightedInstructionBudget (RAM.wordWidth ((code true).compilationBound heap sw)) (8*sw) ≤ P.eval n := stage_time _ _ cross_fuel heapLimit

/-- From the supplied split tables and public stage parameters, both calls
have a polynomial bit-time bound through the first capped traversal, including
the first unsuccessful selection test. -/
theorem raw_stages (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j q M cap (heap : HeapState 51),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let s := PairParameters.seedQuota D M
    let ow := RawPrefixMachine.budget false n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
      (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t t cap
    let sw := RawPrefixMachine.budget true n m D (PairParameters.maskDraws n D s) (PairParameters.seedDraws n M)
      (2*n) (D/(128*q)) s cap
    let code := fun seed => RawPrefixMachine.code seed
    RAM.weightedInstructionBudget (RAM.wordWidth ((code false).compilationBound heap ow)) (8*ow) ≤ P.eval n ∧
    RAM.weightedInstructionBudget (RAM.wordWidth ((code true).compilationBound heap sw)) (8*sw) ≤ P.eval n := stage_time _ _ raw_fuel heapLimit

/-- At both stage parameter choices, the same weighted running-time bound includes
all queries and deterministic work up to the first search report or cap failure. -/
theorem report_stages (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j q M cap (heap : HeapState 53),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let s := PairParameters.seedQuota D M
    let ow := ReportPrefixMachine.budget false n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
      (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t t cap
    let sw := ReportPrefixMachine.budget true n m D (PairParameters.maskDraws n D s) (PairParameters.seedDraws n M)
      (2*n) (D/(128*q)) s cap
    let code := fun seed => ReportPrefixMachine.code seed
    RAM.weightedInstructionBudget (RAM.wordWidth ((code false).compilationBound heap ow)) (8*ow) ≤ P.eval n ∧
    RAM.weightedInstructionBudget (RAM.wordWidth ((code true).compilationBound heap sw)) (8*sw) ≤ P.eval n := stage_time _ _ report_fuel heapLimit
/-- Both complete pair variants, including the transposed pass on the actual
first remainder, have polynomial bit cost at the paper's parameter choices. -/
theorem pair_stages (heapLimit : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m D j q M cap (heap : HeapState 64),
    m ≤ n^2 → D ≤ n → M ≤ (2*(n+1))^7 → heap.heap.length ≤ heapLimit.eval n → cap ≤ n+32+DrawWork.drawLimit n →
    let t := D/PairParameters.ordinaryDivisor
    let s := PairParameters.seedQuota D M
    let ow := ScreenedPairMachine.budget false n m D (PairParameters.maskDraws n D t) PairParameters.flagDraws
      (PairParameters.trials n (PairParameters.denominator D (Partial.rateExponent j))) t t cap
    let sw := ScreenedPairMachine.budget true n m D (PairParameters.maskDraws n D s) (PairParameters.seedDraws n M)
      (2*n) (D/(128*q)) s cap
    let code := fun seed => ScreenedPairMachine.code seed
    RAM.weightedInstructionBudget (RAM.wordWidth ((code false).compilationBound heap ow)) (8*ow) ≤ P.eval n ∧
    RAM.weightedInstructionBudget (RAM.wordWidth ((code true).compilationBound heap sw)) (8*sw) ≤ P.eval n := stage_time _ _ pair_fuel heapLimit

end OptimalSorting.ScreenTime
