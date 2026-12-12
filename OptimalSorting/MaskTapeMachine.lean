import OptimalSorting.SampledColumnsRAM
import OptimalSorting.WitnessProbeMachine

namespace OptimalSorting.MaskTapeMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open SampleCount CellScanMachine PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def advance : Code 14 := opsCode [.right 6 6,.right 7 7]
def found : Code 14 := opsCode [.left 13 7,.clear 6]
def body : Code 14 := .seq (equal 6 10) (.branch 2 advance found)
def loop : Code 14 := .loop 6 body

/-- The two cursors run over the sorted column identifiers and the corresponding
sample groups. The search is called only for a live column. -/
theorem loop_exec (f : ℕ → Data) (xs : List ℕ) (y B : ℕ) (hy : y∈xs) (hB : ∀ x∈xs, x≤B)
    (s : Store 14) (h6 : s 6 = Data.list (xs.map Data.unary)) (h7 : s 7 = Data.list (xs.map f))
    (h10 : s 10 = Data.unary y) :
    ∃ out c, Exec loop s out c ∧ c ≤ xs.length*(7*B+24)+1 ∧ out 13 = f y := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨b,c,hb,hc,h2⟩ := equal_exec 6 10 (by decide) x y _ s h6 h10
    have hb6 := (hb.frame 6 (by decide)).trans h6
    have hb7 := (hb.frame 7 (by decide)).trans h7
    have hx := hB x (by simp)
    by_cases hxy : x=y
    · let d := opsRun [.left 13 7,.clear 6] b
      have hd : Exec found b d 5 := opsCode_exec ..
      have he : Exec body s d (1+c+(1+5)) := Exec.seq hb (Exec.branch_pair (by simpa [hxy,Data.bit] using h2) hd)
      refine ⟨d,_,Exec.loop_pair h6 he (Exec.loop_nil (show d 6 = .nil from rfl)),?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul xs.length]; omega
      · simp [d,opsRun,Op.apply,hb7,Data.list,Data.left,hxy]
    · let d := opsRun [.right 6 6,.right 7 7] b
      have hd : Exec advance b d 5 := opsCode_exec ..
      have he : Exec body s d (1+c+(1+5)) := Exec.seq hb (Exec.branch_nil (by simpa [hxy,Data.bit] using h2) hd)
      obtain ⟨out,v,ho,hv,hout⟩ := ih (by simpa [Ne.symm hxy] using hy) (fun z hz => hB z (.tail _ hz)) d
        (by simp [d,opsRun,Op.apply,hb6,Data.list,Data.right]) (by simp [d,opsRun,Op.apply,hb7,Data.list,Data.right])
        ((he.frame 10 (by decide)).trans h10)
      exact ⟨out,_,Exec.loop_pair h6 he ho,by rw [List.length_cons,Nat.succ_mul xs.length]; omega,hout⟩

def setup : Code 26 := opsCode [.left 6 22,.right 7 22,.copy 10 11]
def prepare : Code 26 := opsCode [.copy 14 13,.copy 6 21,.copy 8 23,.copy 9 24]
def code : Block 26 := .seq (.base (.pure setup)) (.seq (.base (.pure (loop.rename (TallyMachine.low (by decide)))))
  (.seq (.base (.pure prepare)) (ColumnTestMachine.code 3 4)))

def budget (n m D t k : ℕ) := m*(7*(n+m+1)^2+24)+ColumnTestMachine.budget n m D t k 3 4+20

structure Inputs (a : Incidences.Array G) (R C : Finset ℕ) (rev : Bool) (t : ℕ) {k : ℕ}
    (w : ℕ → Tape k (Fin a.width)) (s : Store 26) : Prop where
  threshold : s 18 = Data.unary t
  width : s 19 = Data.unary a.width
  cols : s 21 = SplitMachine.table a (!rev)
  groups : s 22 = .pair (Data.list ((sortRows C).map Data.unary))
    (Data.list ((sortRows C).map fun y => OrdinaryMachine.tapeData (w y)))
  mask : s 23 = liveMask a R
  arcs : s 24 = SplitMachine.arcs a

theorem code_exec (a : Incidences.Array G) (R C : Finset ℕ) (hr : R ⊆ a.allSlots) (rev : Bool)
    (quota y t : ℕ) {k : ℕ} (w : ℕ → Tape k (Fin a.width)) (hy : y∈C)
    (hC : C ⊆ a.columns a.allSlots rev) (s : Store 26) (hin : Inputs a R C rev t w s)
    (h11 : s 11 = Data.unary y) (h : Hidden G) (tape : ℕ → Fin 2) (i q : ℕ) :
    let slots := a.columnSlot R hr rev quota y
    ∃ out c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) tape 0 1 13 code s i q out i
      (q+(List.ofFn (w y)).countP fun z => (slots z).isSome) c ∧ c ≤ budget n a.edges.length a.width t k ∧
      out 2 = Data.bit (decide (3*t*k ≤ 4*a.width*CrossCost.hits (Mask.badSet h slots) (w y))) := by
  let d := opsRun [.left 6 22,.right 7 22,.copy 10 11] s
  have hd : Exec setup s d 7 := opsCode_exec ..
  let f := fun y => OrdinaryMachine.tapeData (w y)
  let B := (n+a.edges.length+1)^2
  have bound (x : ℕ) (hx : x∈sortRows C) : x≤B := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hC ((Finset.mem_sort _).mp hx))
    exact SplitMachine.identifier_bound a (!rev) (mem_range.mp hj)
  obtain ⟨u,c,hu,hc,hu13⟩ := loop_exec f (sortRows C) y B ((Finset.mem_sort _).mpr hy) bound (d ∘ TallyMachine.low (by decide))
    (by simp [d,opsRun,Op.apply,Function.comp_apply,TallyMachine.low,hin.groups,Data.left])
    (by simp [d,opsRun,Op.apply,Function.comp_apply,TallyMachine.low,hin.groups,Data.right,f])
    (by simp [d,opsRun,Op.apply,Function.comp_apply,TallyMachine.low,h11])
  obtain ⟨b,hb,rep⟩ := hu.rename _ (TallyMachine.low_inj _) d rfl
  let g := opsRun [.copy 14 13,.copy 6 21,.copy 8 23,.copy 9 24] b
  have hg : Exec prepare b g 9 := opsCode_exec ..
  have he := Exec.seq hd hb
  have hh : ColumnTestMachine.Inputs a R rev y t (List.ofFn (w y)) g := by
    constructor
    · simpa [g,opsRun,Op.apply] using (he.frame 21 (by decide)).trans hin.cols
    · simpa [g,opsRun,Op.apply] using (he.frame 23 (by decide)).trans hin.mask
    · simpa [g,opsRun,Op.apply] using (he.frame 24 (by decide)).trans hin.arcs
    · exact (hg.frame 10 (by decide)).trans ((hb.frame 10 (by decide)).trans (by simp [d,opsRun,Op.apply,h11]))
    · simpa [g,opsRun,Op.apply,f,OrdinaryMachine.tapeData] using (congrFun rep 13).trans hu13
    · exact (hg.frame 18 (by decide)).trans ((he.frame 18 (by decide)).trans hin.threshold)
    · exact (hg.frame 19 (by decide)).trans ((he.frame 19 (by decide)).trans hin.width)
  obtain ⟨out,v,ho,hv,h2⟩ := ColumnTestMachine.code_exec a R hr rev quota y t 3 4 _ h g hh tape i q
  refine ⟨out,_,BlockExec.seq (.base (.pure hd i)) (BlockExec.seq (.base (.pure hb i)) (BlockExec.seq (.base (.pure hg i)) ho)),?_,?_⟩
  · simp only [sortRows,length_sort] at hc
    have hm := (card_le_card hC).trans (SampledColumnsMachine.card_bound a a.allSlots (Subset.refl _) rev)
    have hh := Nat.mul_le_mul_right (7*B+24) hm
    simp only [List.length_ofFn] at hv; unfold budget; dsimp only [B] at hc hh; omega
  · simpa only [List.length_ofFn,Mask.count_hits] using h2

end OptimalSorting.MaskTapeMachine
