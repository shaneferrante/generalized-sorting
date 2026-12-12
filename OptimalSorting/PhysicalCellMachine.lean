import OptimalSorting.CellScanMachine
import OptimalSorting.QueryListRAM

namespace OptimalSorting.PhysicalCellMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM CellScanMachine
variable {n : ℕ} {G : Graph n}

def atSlot (a : Incidences.Array G) (j : ℕ) :=
  ((a.edges[j]?).map fun e => SplitMachine.arcData (a.arc e)).getD .nil

def arcValue (z : Edge G × Bool) := SplitMachine.arcData (oriented z.1.val z.2)

def liveMask (a : Incidences.Array G) (R : Finset ℕ) :=
  listData (fun j => Data.bit (decide (j∈R))) (List.range a.edges.length)

theorem payload (a : Incidences.Array G) :
    listData (atSlot a) (List.range a.edges.length) = SplitMachine.arcs a := by
  unfold listData SplitMachine.arcs
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hi hj
    have hj' : j<a.edges.length := by simpa using hi
    simp [atSlot,List.getElem?_eq_getElem hj']

theorem find_physical (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (u y : ℕ) :
    ((List.range a.edges.length).find? (matchCell (a.code rev) (a.code (!rev)) (fun j => decide (j ∈ R)) u y)).map
      (atSlot a) = (a.physical R hr rev u y).map arcValue := by
  let test := matchCell (a.code rev) (a.code (!rev)) (fun j => decide (j ∈ R)) u y
  have htest (j : ℕ) : test j = true ↔ j∈R ∧ a.code rev j = u ∧ a.code (!rev) j = y := by
    simp [test,matchCell,and_assoc]
  change ((List.range a.edges.length).find? test).map _ = _
  cases hf : (List.range a.edges.length).find? test with
  | none =>
    have he : ¬(a.cells R rev u y).Nonempty := by
      rintro ⟨j,hj⟩
      obtain ⟨hR,hv⟩ := mem_filter.mp hj
      exact List.find?_eq_none.mp hf j (List.mem_range.mpr (mem_range.mp (hr hR))) ((htest j).mpr ⟨hR,hv⟩)
    simp [Array.physical,he]
  | some j =>
    obtain ⟨hR,hu,hy⟩ := (htest j).mp (List.find?_some hf)
    have hj := mem_range.mp (hr hR)
    rw [← hu,← hy,a.physical_at R hr rev hR]
    simp [atSlot,List.getElem?_eq_getElem hj,arcValue,Array.arc]

def scanBudget (n m : ℕ) := m*(14*(n+m+1)^2+49)+7

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (u y : ℕ) (s : Store 14) : Prop where
  row : s 6 = SplitMachine.table a rev
  col : s 7 = SplitMachine.table a (!rev)
  mask : s 8 = liveMask a R
  arcs : s 9 = SplitMachine.arcs a
  rowKey : s 10 = Data.unary u
  colKey : s 11 = Data.unary y

theorem lookup_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (u y : ℕ)
    (s : Store 14) (hin : Inputs a R rev u y s) :
    ∃ t c, Exec CellScanMachine.code s t c ∧ c ≤ scanBudget n a.edges.length ∧
      t 12 = optionData ((a.physical R hr rev u y).map arcValue) := by
  obtain ⟨t,c,ht,hc,ho⟩ := CellScanMachine.code_exec (a.code rev) (a.code (!rev)) (fun j => decide (j ∈ R))
    (atSlot a) u y ((n+a.edges.length+1)^2) (List.range a.edges.length)
    (fun j hj => ⟨SplitMachine.identifier_bound a rev (List.mem_range.mp hj),SplitMachine.identifier_bound a (!rev) (List.mem_range.mp hj)⟩)
    s hin.row hin.col hin.mask (hin.arcs.trans (payload a).symm) hin.rowKey hin.colKey
  rw [find_physical a R hr rev] at ho
  exact ⟨t,c,ht,by simpa [scanBudget] using hc,ho⟩

def device (e : Edge G) (forward : Bool) : Query (Repair.graph G) :=
  ⟨(oriented e.val forward).1,(oriented e.val forward).2,by
    cases forward
    · exact Or.inr e.property
    · exact Or.inl e.property⟩

theorem device_answer (h : Hidden G) (e : Edge G) (forward : Bool) :
    (device e forward).answer (Repair.hidden h) = (h.answer e == forward) := by
  cases forward with
  | true => simpa using QueryListMachine.device_answer h e
  | false =>
    have he := oriented_rank_lt h e
    cases hh : h.answer e with
    | false =>
      simp only [hh,oriented,Bool.false_eq_true,if_false] at he
      exact (Query.answer_spec ..).mpr ((Repair.before_iff h _ _).mpr he)
    | true =>
      simp only [hh,oriented,if_true] at he
      apply Bool.eq_false_iff.mpr
      exact fun hx => (lt_asymm he) ((Repair.before_iff h _ _).mp ((Query.answer_spec ..).mp hx))

def requestInputs : List (Op 14) := [.left 3 12,.left 4 3,.right 5 3,.clear 0,.clear 1,.clear 13]
def askSlot : Block 14 := .branch 12 (.base (.pure (.op (.clear 2))))
  (.seq (.base (.pure (opsCode requestInputs))) (.ask 4 5 2))

def probe : Block 14 := .seq (.base (.pure CellScanMachine.code)) askSlot

def agrees (h : Hidden G) (z : Option (Edge G × Bool)) :=
  (z.map (fun p => h.answer p.1 == p.2)).getD false

theorem ask_slot_exec (z : Option (Edge G × Bool)) (b : Store 14) (h12 : b 12 = optionData (z.map arcValue))
    (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    ∃ out k, BlockExec (Repair.graph G) (fun t => t.answer (Repair.hidden h)) tape 0 1 13 askSlot
      b i q out i (q+(if z.isSome then 1 else 0)) k ∧ k ≤ 2*n+17 ∧ out 2 = Data.bit (agrees h z) := by
  cases z with
  | none =>
    simp only [Option.map_none] at h12
    let t := (Op.clear (2 : Fin 14)).apply b
    have ht : Exec (.op (.clear 2)) b t 1 := Exec.op _ _
    simp only [Option.isSome_none,Bool.false_eq_true,if_false,Nat.add_zero]
    exact ⟨t,_,BlockExec.branch_nil h12 (.base (.pure ht _)),by omega,rfl⟩
  | some z =>
    obtain ⟨e,before⟩ := z
    let f := opsRun requestInputs b
    have hf : Exec (opsCode requestInputs) b f 13 := opsCode_exec ..
    let query := device e before
    have hu : f 4 = Data.unary query.tail.val := by
      simp [query,device,f,requestInputs,opsRun,Op.apply,h12,optionData,arcValue,SplitMachine.arcData,Data.left]
    have hv : f 5 = Data.unary query.head.val := by
      simp [query,device,f,requestInputs,opsRun,Op.apply,h12,optionData,arcValue,SplitMachine.arcData,Data.left,Data.right]
    have he := BlockExec.ask (G := Repair.graph G) (oracle := fun t => t.answer (Repair.hidden h)) (tape := tape)
      (c := 0) (x := 1) (y := 13) query 4 5 2 f i q hu hv ⟨rfl,rfl,rfl⟩ (by decide) (by decide)
    simp only [Option.isSome_some,if_true]
    refine ⟨_,_,BlockExec.branch_pair h12 (BlockExec.seq (.base (.pure hf _)) he),?_,?_⟩
    · have := query.tail.isLt; have := query.head.isLt; omega
    · simp [agrees,query,device_answer]

/-- Probing a blank cell consumes zero queries. A live cell uses exactly one
allowed physical comparison, including after transposition. -/
theorem probe_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool) (u y : ℕ)
    (s : Store 14) (hin : Inputs a R rev u y s) (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := a.physical R hr rev u y
    ∃ out c, BlockExec (Repair.graph G) (fun t => t.answer (Repair.hidden h)) tape 0 1 13 probe
      s i q out i (q+(if z.isSome then 1 else 0)) c ∧ c ≤ scanBudget n a.edges.length+2*n+18 ∧
      out 12 = optionData (z.map arcValue) ∧ out 2 = Data.bit (agrees h z) := by
  obtain ⟨b,c,hb,hc,h12⟩ := lookup_exec a R hr rev u y s hin
  obtain ⟨out,k,hk,hbound,h2⟩ := ask_slot_exec _ b h12 h tape i q
  exact ⟨out,_,BlockExec.seq (.base (.pure hb _)) hk,by omega,(hk.frame 12 (by decide)).trans h12,h2⟩

end OptimalSorting.PhysicalCellMachine
