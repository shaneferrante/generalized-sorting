import OptimalSorting.HighProbabilityValidationRAM
import OptimalSorting.HighProbabilityRatesRAM
import OptimalSorting.OffsetTable
import OptimalSorting.CallTraceComposition

/-! The active frozen-list test on fresh fair bits. Its table contains the
predicted orientations of the actual physical edges in public order. -/
namespace OptimalSorting.HighProbability.ValidatorMachine
open Model FiniteProgram FairCompiler SampleCount PairParameters CallTrace
open GeneralizedSorting Machine QueryRAM Polynomial
variable {n m : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤51) : Fin r → Fin 51 := Fin.castLE h
private theorem inj {r : ℕ} (h : r≤51) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 51 => j.val) e)

structure Inputs (entries : Fin m → Edge G × Bool) (t cap : ℕ) (s : Store 51) : Prop where
  vertices : s 46=Data.unary n
  width : s 47=Data.unary m
  allowance : s 48=Data.unary t
  capVal : s 49=Data.unary cap
  frozen : s 50=Data.list (ValidationMachine.cells entries)

def load : List (Op 51) := [.copy 30 46,.copy 31 47,.copy 32 48,.clear 33,.clear 34,.clear 35,
  .clear 36,.clear 37,.clear 38,.clear 39,.clear 40,.clear 41,.clear 42,.clear 43,.clear 44,.clear 45]
def count : Code 51 := .seq (opsCode load) ((ParameterProgram.code RatesMachine.validationProgram).rename (low (by decide)))
def offsets : Code 51 := .seq (.op (.copy 0 47)) (OffsetTable.code.rename (low (by decide)))
def args : List (Op 51) := [.copy 14 1,.copy 7 47,.copy 15 49,.copy 16 36]
def prep : Code 51 := .seq count (.seq offsets (opsCode args))
def onSample : List (Op 51) := [.copy 14 21,.copy 15 50,.copy 18 48,.copy 19 47,.copy 20 36]
def finish : Block 51 := .seq (.base (.pure (opsCode onSample))) (ValidationMachine.check.rename (low (by decide)))
def storeResult : List (Op 51) := [.copy 34 18,.copy 35 15]
def active : Block 51 := .seq (.base (.pure prep)) (.seq (.base (VectorMachine.block.rename (low (by decide))))
  (.seq (.base (.pure (opsCode storeResult))) (.branch 34 (.base (.pure .skip)) finish)))

private theorem large_frame {r} (b : Code r) (hr : r≤51) (j : Fin 51) (hj : r≤j.val) :
    j∉(b.rename (low hr)).writes := by
  rw [Code.rename_writes]; rintro hm
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm
  exact (Nat.not_le_of_gt z.isLt) hj

private theorem block_frame {r} (b : Block r) (hr : r≤51) (j : Fin 51) (hj : r≤j.val) :
    j∉(b.rename (low hr)).writes := by
  rw [Block.rename_writes]; rintro hm
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm
  exact (Nat.not_le_of_gt z.isLt) hj

private theorem rand_frame {r} (b : RandomRAM.Block r) (hr : r≤51) (j : Fin 51) (hj : r≤j.val) :
    j∉(b.rename (low hr)).writes := by
  rw [RandomRAM.Block.rename_writes]; rintro hm
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hm
  exact (Nat.not_le_of_gt z.isLt) hj

private theorem prepare_exec : ∃ P : Polynomial ℕ, ∀ {n m : ℕ} {G : Graph n} (entries : Fin m → Edge G × Bool)
    (t cap : ℕ) (s : Store 51) (_hs : Inputs entries t cap s), t≤m → m≤n^2 →
    ∃ a c, Exec prep s a c ∧ c≤P.eval n ∧
      a 14=Data.list (List.ofFn (fun z : Fin m => Data.unary z.val)) ∧ a 7=Data.unary m ∧
      a 15=Data.unary cap ∧ a 16=Data.unary (maskDraws n m t) ∧ a 36=Data.unary (maskDraws n m t) ∧
      a 47=Data.unary m ∧ a 48=Data.unary t ∧ a 50=Data.list (ValidationMachine.cells entries) := by
  obtain ⟨P,hP⟩ := RatesMachine.validation_exec
  refine ⟨P+4*X^2+60,?_⟩
  intro n m G entries t cap s hs ht hm
  let a := opsRun load s
  have ha : Exec (opsCode load) s a 33 := opsCode_exec ..
  have rep : ParameterProgram.Represents (a ∘ low (by decide)) (RatesMachine.validationEntry n m t) := by
    intro j; fin_cases j <;> simp [a,load,opsRun,Op.apply,ParameterProgram.slot,low,Function.comp_apply,
      RatesMachine.validationEntry,StageParametersMachine.entry,hs.vertices,hs.width,hs.allowance,Data.unary]
  obtain ⟨u,c,hu,hc,u6⟩ := hP n m t ht hm _ rep
  obtain ⟨b,hb,repB⟩ := hu.rename _ (inj _) a rfl
  have ec := Exec.seq ha hb
  have keep (j : Fin 51) (hj : 46≤j.val) : b j = s j := (hb.frame j (large_frame _ _ _ hj)).trans
    (ha.frame j ((by decide : ∀ j : Fin 51, 46≤j.val → j∉(opsCode load).writes) _ hj))
  have b36 : b 36=Data.unary (maskDraws n m t) := (congrFun repB (ParameterProgram.slot 6)).trans u6
  let d := (Op.copy (0:Fin 51) 47).apply b
  have hd : Exec (.op (.copy 0 47)) b d 1 := .op _ _
  obtain ⟨v,hv,v1⟩ := OffsetTable.code_exec m (d ∘ low (by decide)) (by change d 0 = _; simpa [d,Op.apply] using (keep 47 (by decide)).trans hs.width)
  obtain ⟨f,hf,repF⟩ := hv.rename _ (inj _) d rfl
  have ef := Exec.seq hd hf
  have preserve (j : Fin 51) (hj : 2≤j.val) : f j = b j := (hf.frame j (large_frame _ _ _ hj)).trans
    (hd.frame j (by
      have ne : j≠0 := by intro e; subst j; contradiction
      simpa [Code.writes,Op.destination] using ne))
  let out := opsRun args f
  have hout : Exec (opsCode args) f out 9 := opsCode_exec ..
  refine ⟨out,_,.seq ec (.seq ef hout),?_,(congrFun repF 1).trans v1,
    (preserve 47 (by decide)).trans ((keep _ (by decide)).trans hs.width),
    (preserve 49 (by decide)).trans ((keep _ (by decide)).trans hs.capVal),
    (preserve 36 (by decide)).trans b36,(preserve 36 (by decide)).trans b36,
    (preserve 47 (by decide)).trans ((keep _ (by decide)).trans hs.width),
    (preserve 48 (by decide)).trans ((keep _ (by decide)).trans hs.allowance),
    (preserve 50 (by decide)).trans ((keep _ (by decide)).trans hs.frozen)⟩
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]; omega

def accepted (entries : Fin m → Edge G × Bool) (h : Hidden G) (t : ℕ) {k : ℕ} (w : Tape k (Fin m)) :=
  !(Model.run h (fun _ => false) (Mask.positive (validationSlots entries) t w) 0).value

def outcome (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool) (t cap i : ℕ) : Result Bool :=
  let k := maskDraws n m t
  let v := VectorDraw.choices m (SamplerWork.coinTape bits) k cap i
  ⟨v.value.map (accepted entries h t),if v.value.isSome then k else 0,v.cap,v.next⟩

theorem traces_active (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool)
    (t cap i : ℕ) (ht : t<m) : Traces (validate entries t) h bits cap i (outcome entries h bits t cap i) := by
  intro β rescue kont
  unfold validate
  rw [dif_pos ht,ColumnDraw.bind_assoc]
  let k := maskDraws n m t
  let step := fun w : Tape k (Fin m) => ((ofFixed (fun _ => false) (Mask.positive (validationSlots entries) t w) 0).map (!·)).bind kont
  have law := VectorDraw.compile_vector (by omega : 0<m) id h bits rescue k cap i step
  change Model.run h bits (compile rescue (((slot m _).vector k).bind step) cap) i = _ at law ⊢
  rw [law]
  let v := VectorDraw.choices m (SamplerWork.coinTape bits) k cap i
  change (let z := Model.run h bits (match v.value with | none => rescue | some w => compile rescue (step w) v.cap) v.next
          ; Model.Run.mk z.value z.queries (v.next-i+z.bits)) = _
  unfold outcome Result.resume
  change _ = (let z := Model.run h bits ((v.value.map _).elim rescue (fun x => compile rescue (kont x) v.cap)) v.next
         ; Model.Run.mk z.value ((if v.value.isSome then k else 0)+z.queries) (v.next-i+z.bits))
  cases hv : v.value with
  | none => simp
  | some w =>
    simp only [Option.map_some,Option.isSome_some,ite_true,Option.elim_some]
    rw [show step w = _ by exact VectorDraw.bind_map ..,CallTrace.fixed_bind]
    simp [accepted,Mask.positive_run,validationSlots,k]

private theorem vector_fuel (C : Polynomial ℕ) : ∃ P : Polynomial ℕ, ∀ n m k cap,
    m ≤ n^2 → k ≤ 2240*n^2*(n+2) → cap ≤ C.eval n → VectorMachine.budget m k cap ≤ P.eval n := by
  let d : Polynomial ℕ := X^2
  let z := 2240*d*(X+2)
  let units := (C+z)*((44*d^2+87*d+90)+4)+3+4*d+22
  refine ⟨z*(units+6)+14,?_⟩
  intro n m k cap hm hk hc
  simp only [units,z,d,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_ofNat,VectorMachine.budget,VectorMachine.unitCost,UniformDrawMachine.budget,UniformDrawMachine.trialBound]
  gcongr

theorem active_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ,
    ∀ {n m : ℕ} {G : Graph n} (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool)
      (t cap i q : ℕ) (s : Store 51), Inputs entries t cap s → t<m → m≤n^2 → cap≤caps.eval n →
      let v := outcome entries h bits t cap i
      Traces (validate entries t) h bits cap i v ∧
        ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
          0 1 13 active s i q out v.next (q+v.queries) c ∧ c≤P.eval n ∧ out 34=Data.bit v.value.isSome ∧
          out 35=Data.unary v.cap ∧ ∀ b, v.value=some b → out 2=Data.bit b := by
  obtain ⟨F,prepTime⟩ := prepare_exec
  obtain ⟨V,vectorTime⟩ := vector_fuel caps
  obtain ⟨T,testTime⟩ := ValidationMachine.check_fuel
  refine ⟨F+V+T+32,?_⟩
  intro n m G entries h bits t cap i q s hs ht hm hcap v
  refine ⟨traces_active entries h bits t cap i ht,?_⟩
  let k := maskDraws n m t
  let tape := SamplerWork.coinTape bits
  let w := VectorDraw.choices m tape k cap i
  obtain ⟨a,d,ha,hd,a14,a7,a15,a16,a36,a47,a48,a50⟩ := prepTime entries t cap s hs ht.le hm
  have bounded : k≤2240*n^2*(n+2) :=
    (DrawWork.ceil_self ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2240 hm) (DrawWork.L_upper n))
  obtain ⟨u,l,hu,hl,u15,u18,u21⟩ := VectorMachine.block_exec (fun z : Fin m => Data.unary z.val)
    tape k cap i (a ∘ low (by decide)) a7 a14 a15 a16
  obtain ⟨b,hb,repB⟩ := hu.rename _ (inj _) a rfl
  have price := hl.trans (vectorTime n m k cap hm bounded hcap)
  let g := opsRun storeResult b
  have hg : Exec (opsCode storeResult) b g 5 := opsCode_exec ..
  have g34 : g 34=Data.bit w.value.isSome := (congrFun repB 18).trans u18
  have g35 : g 35=Data.unary w.cap := (congrFun repB 15).trans u15
  have mainflag : v.value.isSome = w.value.isSome := Option.isSome_map
  rw [mainflag]
  change ∃ out c, BlockExec _ _ tape _ _ _ active s i q out w.next (q+(if w.value.isSome then k else 0)) c ∧
    c≤(F+V+T+32).eval n ∧ out 34=Data.bit w.value.isSome ∧ out 35=Data.unary w.cap ∧
      ∀ b, w.value.map (accepted entries h t)=some b → out 2=Data.bit b
  cases hw : w.value with
  | none =>
    simp only [Option.isSome_none]
    have flag : g 34=.nil := by simpa [hw,Data.bit] using g34
    refine ⟨g,_,.seq (.base (.pure ha i)) (.seq (.base hb) (.seq (.base (.pure hg w.next))
      (.branch_nil flag (.base (.pure (.skip g) w.next))))),?_,flag,g35,by simp⟩
    simp only [Polynomial.eval_add,Polynomial.eval_ofNat]; omega
  | some zs =>
    simp only [Option.isSome_some,ite_true,Option.map_some,Option.some.injEq]
    have flag : g 34=.pair .nil .nil := by simpa [hw,Data.bit] using g34
    let d := opsRun onSample g
    have argsOk : Exec (opsCode onSample) g d 11 := opsCode_exec ..
    have stable (r : Fin 51) (hr : 36≤r.val) : g r = a r :=
      (hg.frame _ ((by decide : ∀ r : Fin 51, 36≤r.val → r∉(opsCode storeResult).writes) r hr)).trans
        (hb.frame _ (rand_frame _ _ _ (by omega)))
    have inputs : ValidationMachine.Inputs entries t zs (d ∘ low (by decide)) := by
      constructor
      · exact (congrFun repB 21).trans (u21 zs hw)
      · exact (stable 50 (by decide)).trans a50
      · exact (stable 48 (by decide)).trans a48
      · exact (stable 47 (by decide)).trans a47
      · exact (stable 36 (by decide)).trans a36
    obtain ⟨f,z,hf,hz,answer⟩ := ValidationMachine.check_exec entries t zs h _ inputs tape w.next q
    obtain ⟨out,ho,rep⟩ := hf.rename _ (inj _) d rfl
    have sub := BlockExec.seq (.base (.pure argsOk w.next)) ho
    refine ⟨out,_,.seq (.base (.pure ha i)) (.seq (.base hb) (.seq (.base (.pure hg w.next))
      (.branch_pair flag sub))),?_,?_,?_,?_⟩
    · have bound := hz.trans (testTime n m t k ht.le hm bounded)
      simp only [Polynomial.eval_add,Polynomial.eval_ofNat]; omega
    · exact (ho.frame _ (block_frame _ _ _ (by decide))).trans flag
    · exact (ho.frame _ (block_frame _ _ _ (by decide))).trans g35
    · rintro _ rfl; exact (congrFun rep 2).trans answer

/-- Test m < t+1. Comparing with m on the left keeps the time bound independent
of the numerical size of the incoming allowance on the skip path. -/
def decideSkip : Code 51 := .seq (opsCode [.copy 0 47,.clear 3,.pair 1 3 48]) (compareCode.rename (low (by decide)))
def acceptNow : List (Op 51) := [.clear 3,.pair 2 3 3,.copy 34 2,.copy 35 49]
def code : Block 51 := .seq (.base (.pure decideSkip)) (.branch 2 active (.base (.pure (opsCode acceptNow))))

private theorem decide_exec (entries : Fin m → Edge G × Bool) (t cap : ℕ) (s : Store 51) (hs : Inputs entries t cap s) :
    ∃ b c, Exec decideSkip s b c ∧ c≤5*m+14 ∧ b 2=Data.bit (decide (m<t+1)) ∧ Inputs entries t cap b := by
  let ops : List (Op 51) := [.copy 0 47,.clear 3,.pair 1 3 48]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 7 := opsCode_exec ..
  obtain ⟨u,d,hu,hd,u2,_⟩ := compareCode_exec m (t+1) (a ∘ low (by decide))
    (by simp [Function.comp_apply,low,a,ops,opsRun,Op.apply,hs.width])
    (by simp [Function.comp_apply,low,a,ops,opsRun,Op.apply,hs.allowance,Data.unary])
  obtain ⟨b,hb,rep⟩ := hu.rename _ (inj _) a rfl
  have keep (j : Fin 51) (hj : 46≤j.val) : b j=s j := (hb.frame _ (large_frame _ _ _ (by omega))).trans
    (ha.frame _ ((by decide : ∀ j : Fin 51, 46≤j.val → j∉(opsCode ops).writes) _ hj))
  exact ⟨b,_,.seq ha hb,by omega,(congrFun rep 2).trans u2,
    (keep _ (by decide)).trans hs.vertices,(keep _ (by decide)).trans hs.width,(keep _ (by decide)).trans hs.allowance,
    (keep _ (by decide)).trans hs.capVal,(keep _ (by decide)).trans hs.frozen⟩

def result (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool) (t cap i : ℕ) :=
  if t<m then outcome entries h bits t cap i else CallTrace.pure true cap i

theorem validator_exec (caps : Polynomial ℕ) : ∃ P : Polynomial ℕ,
    ∀ {n m : ℕ} {G : Graph n} (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool)
      (t cap i q : ℕ) (s : Store 51), Inputs entries t cap s → m≤n^2 → cap≤caps.eval n →
      let v := result entries h bits t cap i
      Traces (validate entries t) h bits cap i v ∧
        ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
          0 1 13 code s i q out v.next (q+v.queries) c ∧ c≤P.eval n ∧ out 34=Data.bit v.value.isSome ∧
          out 35=Data.unary v.cap ∧ ∀ b, v.value=some b → out 2=Data.bit b := by
  obtain ⟨A,hA⟩ := active_exec caps
  refine ⟨A+5*X^2+26,?_⟩
  intro n m G entries h bits t cap i q s hs hm hc v
  obtain ⟨a,k,ha,hk,a2,inputs⟩ := decide_exec entries t cap s hs
  by_cases ht : t<m
  · obtain ⟨trace,b,d,hb,hd,keep,cap',answer⟩ := hA entries h bits t cap i q a inputs ht hm hc
    have test : a 2=.nil := by simpa [show ¬m<t+1 by omega,Data.bit] using a2
    have heq : v=outcome entries h bits t cap i := if_pos ht
    rw [heq]; refine ⟨@trace,b,_,.seq (.base (.pure ha i)) (.branch_nil test hb),?_,keep,cap',answer⟩
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_ofNat]; omega
  · have test : a 2=.pair .nil .nil := by simpa [show m<t+1 by omega,Data.bit] using a2
    let b := opsRun acceptNow a
    have hb : Exec (opsCode acceptNow) a b 9 := opsCode_exec ..
    have heq : v=CallTrace.pure true cap i := if_neg ht
    rw [heq,validate,dif_neg ht]
    refine ⟨@traces_pure _ _ _ true h bits cap i,b,_,.seq (.base (.pure ha i)) (.branch_pair test (.base (.pure hb i))),
      ?_,rfl,inputs.capVal,?_⟩
    · simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_ofNat]; omega
    · rintro _ ⟨⟩; rfl

/-- With the actual frozen edge list in the input registers, a single bounded-word
program performs the complete public validation, including fresh sampling and
rejection. Its physical query count agrees with the fair-bit trace. -/
theorem validator_words (caps H : Polynomial ℕ) : ∃ F T : Polynomial ℕ,
    ∀ {n m : ℕ} {G : Graph n} (entries : Fin m → Edge G × Bool) (h : Hidden G) (bits : ℕ → Bool)
      (t cap i q : ℕ) (s : Store 51) (heap : HeapState 51), Inputs entries t cap s → m≤n^2 →
      cap≤caps.eval n → StoreRep heap s → heap.heap.Bounded → heap.heap.length≤H.eval n →
      let v := result entries h bits t cap i
      let z := code.wordResult (Repair.graph G) 0 1 13 heap (F.eval n)
        (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i q
      Traces (validate entries t) h bits cap i v ∧ z.value.pc.val=code.codeSize ∧
        z.nextBit=v.next ∧ z.queries=q+v.queries ∧ z.value.state.readData 1 (z.value.state.regs 34)=Data.bit v.value.isSome ∧
        (∀ b, v.value=some b → z.value.state.readData 1 (z.value.state.regs 2)=Data.bit b) ∧
        RAM.weightedInstructionBudget (RAM.wordWidth (code.compilationBound heap (F.eval n))) (8*F.eval n) ≤ T.eval n := by
  obtain ⟨F,hF⟩ := validator_exec caps
  refine ⟨F,8*F*(H+8*F+C (code.codeSize+55)),?_⟩
  intro n m G entries h bits t cap i q s heap hs hm hc rep bounded hh v z
  obtain ⟨tr,b,d,he,hd,h34,_,h2⟩ := hF entries h bits t cap i q s hs hm hc
  obtain ⟨pc,hi,hq,w,hw,hr⟩ := he.compile_words (by decide) heap rep bounded _ hd
  have small (x : Bool) : (Data.bit x).nodes≤1 := by cases x <;> decide
  refine ⟨@tr,pc,hi,hq,(representedWord_readData w b _ hw hr 34 1 (h34 ▸ small _)).trans h34,?_,?_⟩
  · intro val hv; have eq := h2 val hv
    exact (representedWord_readData w b _ hw hr 2 1 (eq ▸ small _)).trans eq
  · have width : RAM.wordWidth (code.compilationBound heap (F.eval n))+1≤heap.heap.length+8*F.eval n+(code.codeSize+55) := by
      have hl := Nat.log2_le_self (code.compilationBound heap (F.eval n)); unfold RAM.wordWidth
      dsimp only [Block.compilationBound] at hl ⊢; omega
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat]
    exact Nat.mul_le_mul_left _ (width.trans (by gcongr))

end OptimalSorting.HighProbability.ValidatorMachine
