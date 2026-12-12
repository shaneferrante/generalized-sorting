import OptimalSorting.CoarseSplitRAM
import OptimalSorting.VectorMachine

/-! Sample the training list from the public pending list, then perform the coarse
comparisons and degree split on the same store. -/
namespace OptimalSorting.SampledCoarseMachine
open Model Finset Incidences SampleCount GeneralizedSorting GeneralizedSorting.Machine QueryRAM
variable {n : ℕ} {G : Graph n}

def entry (F : Finset (Edge G)) (j : Fin (edgeList F).length) := (Partial.edgeEnum F j).val

def training {k : ℕ} (F : Finset (Edge G)) (w : Tape k (Fin (edgeList F).length)) :=
  Coarse.training (F := F) (fun j => Partial.edgeEnum F (w j))

def array {k : ℕ} (F : Finset (Edge G)) (h : Hidden G) (w : Tape k (Fin (edgeList F).length)) :=
  predictArray F (orderPredict (topSort (trueArcs h (training F w)) univ n)) (F.card ⌈/⌉ n)

def encoded (F : Finset (Edge G)) (j : Fin (edgeList F).length) := OrderArcMachine.edgeData (entry F j)

theorem entries_eq (F : Finset (Edge G)) : Data.list (List.ofFn (encoded F)) = QueryListMachine.inputList (edgeList F) := by
  unfold QueryListMachine.inputList
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hi hj
    simp [encoded,entry,Partial.edgeEnum,OrderArcMachine.edgeData,SplitMachine.arcData,QueryListMachine.device,queryData]

theorem items_eq {k : ℕ} (F : Finset (Edge G)) (w : Tape k (Fin (edgeList F).length)) :
    Data.list (VectorMachine.items (encoded F) w) = QueryListMachine.inputList (training F w) := by
  unfold QueryListMachine.inputList VectorMachine.items
  congr 1
  apply List.ext_getElem
  · simp [training,Coarse.training]
  · intro j hi hj
    simp [training,Coarse.training,encoded,entry,OrderArcMachine.edgeData,SplitMachine.arcData,QueryListMachine.device,queryData]

def low {k : ℕ} (hk : k ≤ 30) : Fin k → Fin 30 := Fin.castLE hk
theorem low_inj {k : ℕ} (hk : k ≤ 30) : Function.Injective (low hk) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin 30 => i.val) h)

def sizeCode : Code 30 := .seq (.op (.copy 0 26)) (lengthCode.rename (low (by decide)))
def inputs : List (Op 30) := [.copy 7 1,.copy 14 26,.copy 15 28,.copy 16 29]
def sampleBlock : Block 30 := .seq (.base (.pure (.seq sizeCode (opsCode inputs))))
  (.base (VectorMachine.block.rename (low (by decide))))

def startCoarse : Block 30 := .seq (.base (.pure (.op (.copy 24 21))))
  (CoarseSplitMachine.block.rename (low (by decide)))

def block : Block 30 := .seq sampleBlock (.seq (.base (.pure (opsCode [.copy 28 15,.copy 29 18])))
  (.branch 29 (.base (.pure .skip)) startCoarse))

def budget (n m k cap : ℕ) := 4*m+VectorMachine.budget m k cap+CoarseSplitMachine.budget n m k+28

theorem size_exec (es : List Data) (s : Store 30) (h26 : s 26 = Data.list es) :
    ∃ t, Exec sizeCode s t (4*es.length+7) ∧ t 1 = Data.unary es.length := by
  let a := (Op.copy (0 : Fin 30) 26).apply s
  obtain ⟨u,hu,hu1,_⟩ := lengthCode_exec es (a ∘ low (by decide))
    (by simpa [low,a,Op.apply,Function.comp_apply] using h26)
  obtain ⟨t,ht,hr⟩ := hu.rename _ (low_inj _) a rfl
  refine ⟨t,?_,(congrFun hr 1).trans hu1⟩
  have hh := Exec.seq (Exec.op (.copy 0 26) s) ht
  convert hh using 1; omega

theorem sample_exec (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (k cap i q : ℕ) (s : Store 30)
    (h26 : s 26 = QueryListMachine.inputList (edgeList F)) (h28 : s 28 = Data.unary cap)
    (h29 : s 29 = Data.unary k) :
    let v := VectorDraw.choices (edgeList F).length tape k cap i
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 20 21 22
      sampleBlock s i q t v.next q c ∧ c ≤ 4*F.card+VectorMachine.budget F.card k cap+18 ∧
      t 15 = Data.unary v.cap ∧ t 18 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → t 21 = QueryListMachine.inputList (training F w) := by
  have hin := h26.trans (entries_eq F).symm
  obtain ⟨a,ha,ha1⟩ := size_exec _ s hin
  simp only [List.length_ofFn] at ha ha1
  let b := opsRun inputs a
  have hb : Exec (opsCode inputs) a b 9 := opsCode_exec ..
  have ha26 := (ha.frame 26 (by decide)).trans hin
  have ha28 := (ha.frame 28 (by decide)).trans h28
  have ha29 := (ha.frame 29 (by decide)).trans h29
  obtain ⟨u,c,hu,hc,hu15,hu18,hu21⟩ := VectorMachine.block_exec (encoded F) tape k cap i (b ∘ low (by decide))
    (by simp [low,b,inputs,opsRun,Op.apply,ha1,Function.comp_apply])
    (by simp [low,b,inputs,opsRun,Op.apply,ha26,Function.comp_apply])
    (by simp [low,b,inputs,opsRun,Op.apply,ha28,Function.comp_apply])
    (by simp [low,b,inputs,opsRun,Op.apply,ha29,Function.comp_apply])
  obtain ⟨t,ht,hr⟩ := hu.rename _ (low_inj _) b rfl
  refine ⟨t,_,BlockExec.seq (.base (.pure (Exec.seq ha hb) _)) (.base ht),?_,(congrFun hr 15).trans hu15,
    (congrFun hr 18).trans hu18,fun w hw => (congrFun hr 21).trans ((hu21 w hw).trans (items_eq F w))⟩
  rw [edgeList_length] at hc ⊢; omega

theorem block_exec (F : Finset (Edge G)) (h : Hidden G) (tape : ℕ → Fin 2) (k cap i q : ℕ) (s : Store 30)
    (h27 : s 27 = Data.unary n) (h26 : s 26 = QueryListMachine.inputList (edgeList F)) (h28 : s 28 = Data.unary cap)
    (h29 : s 29 = Data.unary k) :
    let v := VectorDraw.choices (edgeList F).length tape k cap i
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 20 21 22
      block s i q t v.next (q+(if v.value.isSome then k else 0)) c ∧ c ≤ budget n F.card k cap ∧
      t 28 = Data.unary v.cap ∧ t 29 = Data.bit v.value.isSome ∧
      ∀ w, v.value = some w → t 18 = SplitMachine.table (array F h w) false ∧
        t 15 = SplitMachine.table (array F h w) true ∧ t 17 = SplitMachine.arcs (array F h w) ∧
        t 11 = Data.unary (array F h w).width ∧
        t 23 = Data.list ((topSort (trueArcs h (training F w)) univ n).map fun v => Data.unary v.val) := by
  let v := VectorDraw.choices (edgeList F).length tape k cap i
  obtain ⟨a,c,ha,hc,ha15,ha18,ha21⟩ := sample_exec F h tape k cap i q s h26 h28 h29
  let ops : List (Op 30) := [.copy 28 15,.copy 29 18]
  let b := opsRun ops a
  have hb : Exec (opsCode ops) a b 5 := opsCode_exec ..
  have hb28 : b 28 = Data.unary v.cap := by simpa [b,ops,opsRun,Op.apply] using ha15
  have hb29 : b 29 = Data.bit v.value.isSome := by simpa [b,ops,opsRun,Op.apply] using ha18
  have hf (j : Fin 30) (hj : 26 ≤ j.val) (hsize : j ∉ sizeCode.writes) (hin : j ∉ (opsCode inputs).writes) : a j = s j := by
    apply ha.frame
    simp only [sampleBlock,Block.writes,RandomRAM.Block.writes,Code.writes,Finset.mem_union,RandomRAM.Block.rename_writes]
    intro hm
    rcases hm with (hs | hi) | hvec
    · exact hsize hs
    · exact hin hi
    · obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hvec
      have hh := congrArg Fin.val hz
      change z.val = j.val at hh; omega
  change ∃ t c, BlockExec _ _ _ _ _ _ _ _ _ _ t v.next (q+(if v.value.isSome then k else 0)) c ∧ _
  cases hv : v.value with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero]
    refine ⟨b,_,BlockExec.seq ha (BlockExec.seq (.base (.pure hb _)) (BlockExec.branch_nil
      (by simpa [hv,Data.bit] using hb29) (.base (.pure (Exec.skip b) _)))),by unfold budget; omega,hb28,?_,?_⟩
    · simpa [hv] using hb29
    · simp
  | some w =>
    let d := (Op.copy (24 : Fin 30) 21).apply b
    have hd : Exec (.op (.copy 24 21)) b d 1 := Exec.op _ _
    have htrain := ha21 w hv
    have hd24 : d 24 = QueryListMachine.inputList (training F w) := by
      simpa [d,b,ops,opsRun,Op.apply] using htrain
    have hd26 := (hd.frame 26 (by decide)).trans ((hb.frame 26 (by decide)).trans ((hf 26 (by decide) (by decide) (by decide)).trans h26))
    have hd27 := (hd.frame 27 (by decide)).trans ((hb.frame 27 (by decide)).trans ((hf 27 (by decide) (by decide) (by decide)).trans h27))
    have henc : QueryListMachine.inputList (edgeList F) = Data.list ((edgeList F).map OrderArcMachine.edgeData) := by
      rw [QueryListMachine.inputList,List.map_map]; rfl
    obtain ⟨u,kc,hu,hkc,h18,h15,h17,h11,h23⟩ := CoarseSplitMachine.exec F (training F w) h (d ∘ low (k := 28) (by decide))
      (by simpa [low] using hd27) (by simpa [low] using hd26.trans henc) (by simpa [low] using hd24) tape v.next q
    obtain ⟨t,ht,hr⟩ := hu.rename _ (low_inj _) d rfl
    have ht' (j : Fin 30) (hj : 28 ≤ j.val) : t j = d j := by
      apply ht.frame; rw [Block.rename_writes]
      intro hm; obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hm
      have hh := congrArg Fin.val hz; change z.val = j.val at hh; omega
    have hlen : (training F w).length = k := by simp [training,Coarse.training]
    rw [hlen] at ht hkc
    simp only [Option.isSome_some,if_true]
    refine ⟨t,_,BlockExec.seq ha (BlockExec.seq (.base (.pure hb _)) (BlockExec.branch_pair
      (by simpa [hv,Data.bit] using hb29) (BlockExec.seq (.base (.pure hd _)) ht))),by unfold budget; omega,
      (ht' 28 (by decide)).trans ((hd.frame 28 (by decide)).trans hb28),?_,?_⟩
    · exact (ht' 29 (by decide)).trans ((hd.frame 29 (by decide)).trans (by simpa [hv] using hb29))
    · intro z hz
      have eq := Option.some.inj hz; subst z
      exact ⟨(congrFun hr 18).trans h18,(congrFun hr 15).trans h15,(congrFun hr 17).trans h17,
        (congrFun hr 11).trans h11,(congrFun hr 23).trans h23⟩

end OptimalSorting.SampledCoarseMachine
