import OptimalSorting.ColumnTestRAM

namespace OptimalSorting.WitnessProbeMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CellScanMachine PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def low : Fin 3 → Fin 14 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide

/-- Look up register 10 in the indicated parallel list. Beyond its end the
machine returns nil, including for padded witness indices. -/
def readAt (src dst : Fin 14) : Code 14 :=
  .seq (opsCode [.copy 0 10,.copy 1 src]) (.seq (lookupCode.rename low) (.op (.copy dst 2)))

theorem read_exec (src dst : Fin 14) (hs : src ≠ 0) (j : ℕ) (xs : List Data) (s : Store 14)
    (h10 : s 10 = Data.unary j) (hx : s src = Data.list xs) :
    ∃ out, Exec (readAt src dst) s out (4*j+11) ∧ out dst = xs[j]?.getD .nil := by
  let ops : List (Op 14) := [.copy 0 10,.copy 1 src]
  let b := opsRun ops s
  have hb : Exec (opsCode ops) s b 5 := opsCode_exec ..
  obtain ⟨u,hu,hu2,_,_⟩ := lookupCode_exec j xs (b ∘ low)
    (by simpa [b,ops,opsRun,Op.apply,low,Function.comp_apply] using h10)
    (by simpa [b,ops,opsRun,Op.apply,low,Function.comp_apply,hs] using hx)
  obtain ⟨g,hg,rep⟩ := hu.rename _ low_inj b rfl
  refine ⟨_,?_,(show (Op.apply (.copy dst 2) g) dst = g 2 from by simp [Op.apply]).trans ((congrFun rep 2).trans hu2)⟩
  have hh := Exec.seq hb (Exec.seq hg (Exec.op (.copy dst 2) g))
  convert hh using 1; omega

def someArc : Code 14 := .seq (readAt 9 12) (opsCode [.clear 3,.pair 12 12 3])
def lookup : Code 14 := .seq (readAt 6 11) (.seq (readAt 8 12) (.branch 12 .skip someArc))
def code : Block 14 := .seq (.base (.pure lookup)) askSlot
def budget (n j : ℕ) := 12*j+2*n+62

theorem range_read (f : ℕ → Data) (m j : ℕ) :
    ((List.range m).map f)[j]?.getD .nil = if j<m then f j else .nil := by
  by_cases hj : j<m <;> simp [hj]

theorem lookup_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota j : ℕ) (s : Store 14) (h6 : s 6 = SplitMachine.table a (!rev)) (h8 : s 8 = liveMask a R)
    (h9 : s 9 = SplitMachine.arcs a) (h10 : s 10 = Data.unary j) :
    ∃ out c, Exec lookup s out c ∧ c ≤ 12*j+44 ∧
      out 12 = optionData (((a.layout R hr rev quota).slot R j).map arcValue) ∧
      (j ∈ R → out 11 = Data.unary (a.code (!rev) j)) := by
  let xs := List.range a.edges.length
  obtain ⟨b,hb,h11⟩ := read_exec 6 11 (by decide) j (xs.map fun j => Data.unary (a.code (!rev) j)) s h10 h6
  obtain ⟨g,hg,h12⟩ := read_exec 8 12 (by decide) j (xs.map fun j => Data.bit (decide (j∈R))) b
    ((hb.frame 10 (by decide)).trans h10) ((hb.frame 8 (by decide)).trans h8)
  dsimp only [xs] at h11 h12
  rw [range_read] at h11 h12
  have hkey (hj : j∈R) : g 11 = Data.unary (a.code (!rev) j) :=
    (hg.frame 11 (by decide)).trans (by simpa [mem_range.mp (hr hj)] using h11)
  by_cases hj : j∈R
  · have hj' := mem_range.mp (hr hj)
    obtain ⟨d,hd,hd12⟩ := read_exec 9 12 (by decide) j (xs.map (atSlot a)) g
      ((hg.frame 10 (by decide)).trans ((hb.frame 10 (by decide)).trans h10))
      ((hg.frame 9 (by decide)).trans ((hb.frame 9 (by decide)).trans (h9.trans (payload a).symm)))
    let f := opsRun [.clear 3,.pair 12 12 3] d
    have hf : Exec (opsCode [.clear 3,.pair 12 12 3]) d f 5 := opsCode_exec ..
    have he : Exec someArc g f (1+(4*j+11)+5) := Exec.seq hd hf
    have hp : g 12 = Data.bit true := by simpa [hj,hj'] using h12
    refine ⟨f,_,Exec.seq hb (Exec.seq hg (Exec.branch_pair hp he)),by omega,?_,fun h => (he.frame 11 (by decide)).trans (hkey h)⟩
    dsimp only [xs] at hd12; rw [range_read,if_pos hj'] at hd12
    simp [f,opsRun,Op.apply,hd12,SearchProgram.Layout.slot,hj,Array.layout,a.physical_at R hr rev hj,
      atSlot,arcValue,optionData,Array.arc,List.getElem?_eq_getElem hj']
  · have hp : g 12 = .nil := by by_cases hx : j<a.edges.length <;> simpa [hx,hj,Data.bit] using h12
    exact ⟨g,_,Exec.seq hb (Exec.seq hg (Exec.branch_nil hp (Exec.skip g))),by omega,
      by simpa [SearchProgram.Layout.slot,hj,optionData] using hp,hkey⟩

theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota j : ℕ) (s : Store 14) (h6 : s 6 = SplitMachine.table a (!rev)) (h8 : s 8 = liveMask a R)
    (h9 : s 9 = SplitMachine.arcs a) (h10 : s 10 = Data.unary j) (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    let z := (a.layout R hr rev quota).slot R j
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i
      (q+if z.isSome then 1 else 0) c ∧ c ≤ budget n j ∧ out 12 = optionData (z.map arcValue) ∧
      out 2 = Data.bit (agrees h z) ∧ (j∈R → out 11 = Data.unary (a.code (!rev) j)) := by
  obtain ⟨b,c,hb,hc,h12,h11⟩ := lookup_exec a R hr rev quota j s h6 h8 h9 h10
  obtain ⟨out,v,ho,hv,h2⟩ := ask_slot_exec _ b h12 h tape i q
  exact ⟨out,_,BlockExec.seq (.base (.pure hb i)) ho,by unfold budget; omega,(ho.frame 12 (by decide)).trans h12,
    h2,fun hj => (ho.frame 11 (by decide)).trans (h11 hj)⟩

end OptimalSorting.WitnessProbeMachine
