import OptimalSorting.TopologicalRAM
import OptimalSorting.RepairModel
import GeneralizedSorting.QueryAllMachine
import GeneralizedSorting.MachineFullMask
import GeneralizedSorting.MachineArithmetic

/-! A fixed query-machine program for the query-list/topological-sort
subroutine shared by the coarse order and the all-edge fallback. It initializes
the empty orientation and remaining mask from n, and retains the actual outputs
of the comparisons in the same machine store. -/
namespace OptimalSorting.QueryListMachine
open Model Finset GeneralizedSorting GeneralizedSorting.Machine GeneralizedSorting.QueryRAM
variable {n : ℕ} {G : Graph n}

def device (e : Edge G) : Query (Repair.graph G) := ⟨e.val.1,e.val.2,Or.inl e.property⟩

theorem device_answer (h : Hidden G) (e : Edge G) : (device e).answer (Repair.hidden h) = h.answer e := by
  by_cases hh : h.rank e.val.1 < h.rank e.val.2
  · have hv := (Repair.before_iff h _ _).mpr hh
    exact ((Query.answer_spec ..).mpr hv).trans (by simp [Hidden.answer,hh])
  · have hv := mt (Repair.before_iff h _ _).mp hh
    have hb : (device e).answer (Repair.hidden h) ≠ true := mt (Query.answer_spec ..).mp hv
    simpa [Hidden.answer,hh] using Bool.eq_false_iff.mpr hb

theorem device_outcome (h : Hidden G) (xs : List (Edge G)) (A : Finset (Arc n)) :
    queryAllOutcome (fun q => q.answer (Repair.hidden h)) (xs.map device) A = A ∪ trueArcs h xs := by
  induction xs generalizing A with
  | nil => simp [queryAllOutcome,trueArcs]
  | cons e es ih =>
    simp only [List.map_cons,queryAllOutcome,device_answer,ih,trueArcs,List.toFinset_cons]
    have ha : answerArc (device e) (h.answer e) = oriented e.val (h.answer e) := by
      cases hf : h.answer e <;> rfl
    rw [ha,insert_union,union_insert]

def emptyLoop : Code 26 := .loop 0 (.seq (.op (.pair 8 23 8)) (.op (.right 0 0)))
def emptyCode : Code 26 := .seq (opsCode [.copy 0 23,.clear 8]) emptyLoop

theorem empty_loop (k : ℕ) (rows : List Data) (s : Store 26)
    (hc : s 0 = Data.unary k) (hs : s 8 = Data.list rows) (hn : s 23 = Data.unary n) :
    ∃ out, Exec emptyLoop s out (4*k+1) ∧ out 8 = Data.list (List.replicate k (Data.unary n) ++ rows) := by
  induction k generalizing rows s with
  | zero => exact ⟨s,Exec.loop_nil hc,by simpa using hs⟩
  | succ k ih =>
    let a := (Op.pair (8 : Fin 26) 23 8).apply s
    let b := (Op.right (0 : Fin 26) 0).apply a
    have hb : b 0 = Data.unary k := by simp [b,a,Op.apply,hc,Data.unary,Data.right]
    have hb8 : b 8 = Data.list (Data.unary n :: rows) := by simp [b,a,Op.apply,hs,hn,Data.list]
    obtain ⟨out,he,ho⟩ := ih _ b hb hb8 (by simpa [b,a,Op.apply] using hn)
    refine ⟨out,?_,by simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using ho⟩
    have hh := Exec.loop_pair hc (Exec.seq (Exec.op (.pair 8 23 8) s) (Exec.op (.right 0 0) a)) he
    convert hh using 1; omega

theorem empty_code (s : Store 26) (hn : s 23 = Data.unary n) : ∃ out, Exec emptyCode s out (4*n+7) ∧
    out 8 = columnsData (directedColumns (∅ : Finset (Arc n))) := by
  let ops : List (Op 26) := [.copy 0 23,.clear 8]
  have hh := opsCode_exec ops s
  obtain ⟨out,he,ho⟩ := empty_loop (n := n) n [] (opsRun ops s) (by simp [ops,opsRun,Op.apply,hn])
    (by rfl) (by simp [ops,opsRun,Op.apply,hn])
  refine ⟨out,?_,?_⟩
  · have h := Exec.seq hh he
    convert h using 1; simp [ops]; omega
  · have hz (v : Fin n) : columnBits (∅ : Finset (Arc n)) v = List.replicate n false := by simp [columnBits]
    simpa [columnsData,directedColumns,hz,Function.comp_def,Data.bit,← unary_list] using ho

def regs : Fin 17 → Fin 26 := Fin.castLE (by decide)
theorem regs_injective : Function.Injective regs := by decide

def orderCode : Code 26 :=
  .seq (.op (.copy 22 23)) (.seq fullMaskCode (.seq (opsCode [.copy 11 8,.copy 13 23]) (topoCode.rename regs)))

theorem order_code (A : Finset (Arc n)) (s : Store 26) (hn : s 23 = Data.unary n)
    (ha : s 8 = columnsData (directedColumns A)) :
    ∃ out c, Exec orderCode s out c ∧ out 15 = Data.list ((topSort A univ n).map (fun v => Data.unary v.val)) ∧
      c ≤ (4*n+9)+n*(12*n*n+38*n+46)+16 := by
  let a := (Op.copy (22 : Fin 26) 23).apply s
  obtain ⟨b,hm,hb⟩ := fullMaskCode_exec n a (by simp [a,Op.apply,hn])
  let ops : List (Op 26) := [.copy 11 8,.copy 13 23]
  let d := opsRun ops b
  have hd11 : d 11 = columnsData (directedColumns A) := by
    simpa [d,ops,opsRun,Op.apply,a] using (hm.frame 8 (by decide)).trans (by simpa [a,Op.apply] using ha)
  have hd13 : d 13 = Data.unary n := by
    simpa [d,ops,opsRun,Op.apply] using (hm.frame 23 (by decide)).trans (by simpa [a,Op.apply] using hn)
  obtain ⟨sm,cc,he,hc,ho⟩ := topoCode_correct A univ n (d ∘ regs) hd11
    (by simpa [d,ops,opsRun,Op.apply,regs,remainingBits_univ_data] using hb) hd13
  obtain ⟨out,hex,hval⟩ := he.rename regs regs_injective d rfl
  have hcode := Exec.seq (Exec.op (.copy 22 23) s) (Exec.seq hm (Exec.seq (opsCode_exec ops b) hex))
  refine ⟨out,_,hcode,?_,?_⟩
  · exact (congrFun hval 15).trans (ho.trans (by rw [TopologicalRAM.same_list]))
  · dsimp only [ops,List.length_cons,List.length_nil]; omega

def queryOrderBlock : Block 26 := .seq (.base (.pure emptyCode)) (.seq allQueryBlock (.base (.pure orderCode)))
def budget (n m : ℕ) := (4*n+7)+allQueryBudget n m + ((4*n+9)+n*(12*n*n+38*n+46)+16) + 2

theorem query_order_exec (h : Hidden G) (xs : List (Edge G)) (s : Store 26) (hn : s 23 = Data.unary n)
    (hs : s 24 = Data.list ((xs.map device).map queryData)) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 20 21 22 queryOrderBlock
      s i q out i (q+xs.length) c ∧ c ≤ budget n xs.length ∧
      out 15 = Data.list ((topSort (trueArcs h xs) univ n).map (fun v => Data.unary v.val)) := by
  obtain ⟨a,he,ha⟩ := empty_code s hn
  obtain ⟨b,cb,hq,hb,_,hc⟩ := allQueryBlock_exec _ (xs.map device) (fun z => z.answer (Repair.hidden h)) ∅ a ha
    ((he.frame 24 (by decide)).trans hs) tape i q
  rw [device_outcome,empty_union] at hb
  obtain ⟨out,ct,ht,ho,hcost⟩ := order_code (trueArcs h xs) b
    ((hq.frame 23 (by decide)).trans ((he.frame 23 (by decide)).trans hn)) hb
  simp only [List.length_map] at hq hc
  refine ⟨out,_,BlockExec.seq (.base (.pure he _)) (BlockExec.seq hq (.base (.pure ht _))),?_,ho⟩
  unfold budget; omega

end OptimalSorting.QueryListMachine
