import OptimalSorting.WidthMachine
import OptimalSorting.QueryListRAM
import OptimalSorting.SplitRAM

/-! Query the training edges and build both search tables on the same store.
The inputs are the vertex count, training edges and the pending edge list. -/
namespace OptimalSorting.CoarseSplitMachine
open Model Incidences GeneralizedSorting GeneralizedSorting.Machine QueryRAM Finset
variable {n : ℕ} {G : Graph n}

def prepare : Code 19 := .seq WidthMachine.code (.seq (.op (.copy 0 12))
  (.seq OrderArcMachine.code SplitMachine.code))

def prepareBudget (n m : ℕ) :=
  WidthMachine.budget n m + OrderArcMachine.budget n m + SplitMachine.budget n m + 4

set_option maxRecDepth 20000 in
theorem prepare_exec (F : Finset (Edge G)) (xs : List (Vertex n)) (hu : xs.toFinset = univ)
    (hd : xs.Nodup) (s : Store 19) (h12 : s 12 = Data.list (xs.map fun v => Data.unary v.val))
    (h7 : s 7 = Data.unary n) (h8 : s 8 = Data.list ((edgeList F).map OrderArcMachine.edgeData)) :
    let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
    ∃ t c, Exec prepare s t c ∧ c ≤ prepareBudget n F.card ∧
      t 18 = SplitMachine.table a false ∧ t 15 = SplitMachine.table a true ∧
      t 17 = SplitMachine.arcs a ∧ t 11 = Data.unary a.width := by
  let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
  obtain ⟨b,c,hb,hc,h11⟩ := WidthMachine.code_exec _ n s h8 h7
  simp only [List.length_map,edgeList_length] at h11 hc
  let d := (Op.copy (0 : Fin 19) 12).apply b
  have hd' : Exec (.op (.copy 0 12)) b d 1 := Exec.op _ _
  obtain ⟨f,k,hf,hk,ho⟩ := OrderArcMachine.code_exec xs hu hd (edgeList F) d
    (by simpa [d,Op.apply] using (hb.frame 12 (by decide)).trans h12)
    ((hd'.frame 7 (by decide)).trans ((hb.frame 7 (by decide)).trans h7))
    ((hd'.frame 8 (by decide)).trans ((hb.frame 8 (by decide)).trans h8))
  have harcs : f 17 = SplitMachine.arcs a := by
    simpa [SplitMachine.arcs,a,predictArray,Array.arc,List.map_map,Function.comp_def] using ho
  obtain ⟨t,z,ht,hz,h18,h15⟩ := SplitMachine.code_exec a f harcs
    ((hf.frame 11 (by decide)).trans ((hd'.frame 11 (by decide)).trans h11))
  simp only [a,predictArray,edgeList_length] at hz
  rw [edgeList_length] at hk
  have width : f 11 = Data.unary a.width := (hf.frame 11 (by decide)).trans ((hd'.frame 11 (by decide)).trans h11)
  exact ⟨t,_,Exec.seq hb (Exec.seq hd' (Exec.seq hf ht)),by unfold prepareBudget; omega,h18,h15,
    (ht.frame 17 (by decide)).trans harcs,(ht.frame 11 (by decide)).trans width⟩

def queryRegs : Fin 26 → Fin 28 := Fin.castLE (by decide)
def prepRegs : Fin 19 → Fin 28 := Fin.castLE (by decide)
theorem query_inj : Function.Injective queryRegs := by decide
theorem prep_inj : Function.Injective prepRegs := by decide

def setup : List (Op 28) := [.copy 23 15,.copy 12 15,.copy 7 27,.copy 8 26]

def block : Block 28 := .seq (.base (.pure (.op (.copy 23 27))))
  (.seq (QueryListMachine.queryOrderBlock.rename queryRegs)
    (.base (.pure (.seq (opsCode setup) (prepare.rename prepRegs)))))

def budget (n m training : ℕ) :=
  QueryListMachine.budget n training + prepareBudget n m + 13

set_option maxRecDepth 20000 in
theorem exec (F : Finset (Edge G)) (training : List (Edge G)) (h : Hidden G)
    (s : Store 28) (h27 : s 27 = Data.unary n) (h26 : s 26 = Data.list ((edgeList F).map OrderArcMachine.edgeData))
    (h24 : s 24 = QueryListMachine.inputList training) (tape : ℕ → Fin 2) (i q : ℕ) :
    let xs := topSort (trueArcs h training) univ n
    let a := predictArray F (orderPredict xs) (F.card ⌈/⌉ n)
    ∃ t c, BlockExec (Repair.graph G) (fun z => z.answer (Repair.hidden h)) tape 20 21 22 block
        s i q t i (q+training.length) c ∧ c ≤ budget n F.card training.length ∧
        t 18 = SplitMachine.table a false ∧ t 15 = SplitMachine.table a true ∧ t 17 = SplitMachine.arcs a ∧
        t 11 = Data.unary a.width ∧ t 23 = Data.list (xs.map fun v => Data.unary v.val) := by
  let d := (Op.copy (23 : Fin 28) 27).apply s
  have hstart : Exec (.op (.copy 23 27)) s d 1 := Exec.op _ _
  obtain ⟨u,c,hu,hc,hu15⟩ := QueryListMachine.query_order_exec h training (d ∘ queryRegs)
    (by simpa [d,Op.apply,queryRegs,Function.comp_apply] using h27)
    (by simpa [d,Op.apply,queryRegs,Function.comp_apply,QueryListMachine.inputList] using h24) tape i q
  obtain ⟨b,hb,hrep⟩ := hu.rename _ query_inj d rfl
  let xs := topSort (trueArcs h training) univ n
  have hb15 : b 15 = Data.list (xs.map fun v => Data.unary v.val) := (congrFun hrep 15).trans hu15
  have hf (r : Fin 28) (hr : 26 ≤ r.val) : b r = d r := by
    apply hb.frame
    rw [Block.rename_writes]; intro hm
    obtain ⟨v,_,hv⟩ := mem_image.mp hm
    have he := congrArg Fin.val hv
    change v.val = r.val at he
    omega
  let f := opsRun setup b
  have hsetup : Exec (opsCode setup) b f 9 := opsCode_exec ..
  have hb27 := (hf 27 (by decide)).trans ((hstart.frame 27 (by decide)).trans h27)
  have hb26 := (hf 26 (by decide)).trans ((hstart.frame 26 (by decide)).trans h26)
  obtain ⟨hset,hnd,_⟩ := Coarse.topSort_extension _ h.rank (trueArcs_valid h training) n univ (by simp)
  obtain ⟨z,k,hz,hk,h18,h15,h17,h11⟩ := prepare_exec F xs hset hnd (f ∘ prepRegs)
    (by simp [prepRegs,Function.comp_apply,f,setup,opsRun,Op.apply,hb15])
    (by simp [prepRegs,Function.comp_apply,f,setup,opsRun,Op.apply,hb27])
    (by simp [prepRegs,Function.comp_apply,f,setup,opsRun,Op.apply,hb26])
  obtain ⟨t,ht,hr⟩ := hz.rename _ prep_inj f rfl
  refine ⟨t,_,BlockExec.seq (.base (.pure hstart _)) (BlockExec.seq hb (.base (.pure (Exec.seq hsetup ht) _))),
    by unfold budget; omega,(congrFun hr 18).trans h18,(congrFun hr 15).trans h15,(congrFun hr 17).trans h17,(congrFun hr 11).trans h11,
    (ht.frame 23 (by decide)).trans (by simpa [f,setup,opsRun,Op.apply] using hb15)⟩

end OptimalSorting.CoarseSplitMachine
