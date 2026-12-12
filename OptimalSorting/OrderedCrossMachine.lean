import OptimalSorting.SearchOrderMachine

namespace OptimalSorting.OrderedCrossMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SearchProgram.Layout PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def order (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  let p := a.layout R hr rev quota
  let C := I.image p.col
  (p.view (CrossTableMachine.learned p I h)).topo I C C.card

def result (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota : ℕ) (h : Hidden G) :=
  Data.pair (Data.list ((order a R I hr rev quota h).map Data.unary)) (CrossTableMachine.crossTable a R I hr rev quota h)

def setup : List (Op 34) := [.copy 29 32,.copy 28 26,.copy 26 22,.copy 27 23]
def complete : Code 34 := .seq (opsCode setup) (.seq SearchOrderMachine.code (.op (.pair 32 15 29)))
def code : Block 34 := .seq CrossTableMachine.code (.base (.pure complete))
def budget (n m count : ℕ) := CrossTableMachine.budget n m count+SearchOrderMachine.budget n m count+13

set_option maxRecDepth 20000 in
theorem code_exec (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) (s : Store 34) (hin : CrossTableMachine.Inputs a R I rev s)
    (tape : ℕ → Fin 2) (i q : ℕ) :
    let p := a.layout R hr rev quota
    let U := I.image p.row
    let ys := sortRows (I.image p.col)
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i (q+p.crossCost U ys) c ∧
      c ≤ budget n a.edges.length I.card ∧ out 32 = result a R I hr rev quota h := by
  obtain ⟨d,c,hd,hc,d32⟩ := CrossTableMachine.code_exec a R I hr hI rev quota h s hin tape i q
  let b := opsRun setup d
  have hb : Exec (opsCode setup) d b 9 := opsCode_exec ..
  have hh : SearchOrderMachine.Inputs a R I hr rev quota h b := by
    constructor
    · simpa [b,setup,opsRun,Op.apply] using (hd.frame 22 (by decide)).trans hin.rows
    · simpa [b,setup,opsRun,Op.apply] using (hd.frame 23 (by decide)).trans hin.cols
    · simpa [b,setup,opsRun,Op.apply,PrecedenceMatrixMachine.rowData] using (hd.frame 26 (by decide)).trans hin.indices
    · simp [b,setup,opsRun,Op.apply,d32]
  obtain ⟨g,v,hg,hv,h15⟩ := SearchOrderMachine.code_exec a R I hr hI rev quota h b hh
  have g29 := (hg.frame 29 (by decide)).trans hh.crossTable
  have g15 : g 15 = Data.list ((order a R I hr rev quota h).map Data.unary) := h15
  exact ⟨_,_,BlockExec.seq hd (.base (.pure (Exec.seq hb (Exec.seq hg (Exec.op (.pair 32 15 29) g))) i)),by unfold budget; omega,
    by simp [Op.apply,g15,g29,result]⟩

def tableSize (n m count : ℕ) := count*(SearchOrderMachine.idBound n m+1)+CrossTableMachine.tableSize n m count+1

theorem length_topo (g : Search) (I C : Finset ℕ) (k : ℕ) : (g.topo I C k).length≤k := by
  induction k generalizing C with
  | zero => rfl
  | succ k ih => simp only [Search.topo]; split <;> simp [ih]

theorem table_nodes (a : Incidences.Array G) (R I : Finset ℕ) (hr : R⊆a.allSlots) (hI : I⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) : (result a R I hr rev quota h).nodes ≤ tableSize n a.edges.length I.card := by
  let p := a.layout R hr rev quota
  let C := I.image p.col
  let g := p.view (CrossTableMachine.learned p I h)
  let ys := g.topo I C C.card
  have hrow := list_nodes_bound ys Data.unary (SearchOrderMachine.idBound n a.edges.length) (by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (topo_subset g I C C.card (List.mem_toFinset.mpr hy))
    rw [Data.unary_nodes]; exact SplitMachine.identifier_bound a (!rev) (mem_range.mp (hI hj)))
  have hlen : ys.length≤I.card := (length_topo ..).trans (card_image_le (f := p.col))
  have hm := hrow.trans (Nat.mul_le_mul_right _ hlen)
  have ht := CrossTableMachine.table_nodes a R I hr hI rev quota h
  change 1+(Data.list (ys.map Data.unary)).nodes+_ ≤ _
  unfold tableSize; omega

end OptimalSorting.OrderedCrossMachine
