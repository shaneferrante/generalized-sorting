import OptimalSorting.UntouchedRowsMachine
import OptimalSorting.RowScanRAM

namespace OptimalSorting.TraversalStepMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open PhysicalCellMachine SparseMark SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤34) : Fin r → Fin 34 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤34) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 34 => j.val) e)

def B (n m : ℕ) := (n+m+1)^2
def MaskAt (v : Data) (S : Finset ℕ) (limit : ℕ) :=
  ∃ bs, v = bitmap bs ∧ bs.length ≤ limit+1 ∧ WitnessFilterMachine.Represents bs S

theorem emptyMask (limit : ℕ) : MaskAt .nil ∅ limit :=
  ⟨[],rfl,by simp,by intro j; simp [atIndex]⟩

structure Tables (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (s : Store 34) : Prop where
  rows : s 22 = SplitMachine.table a rev
  cols : s 23 = SplitMachine.table a (!rev)
  live : s 24 = liveMask a R
  arcs : s 25 = SplitMachine.arcs a

def untouchedSetup : List (Op 34) := [.copy 18 23,.copy 19 22,.copy 20 24,.copy 21 27,.copy 10 26]
def untouched : Code 34 := .seq (opsCode untouchedSetup) (UntouchedRowsMachine.code.rename (low (by decide)))
def activity : Code 34 := .seq (opsCode [.copy 0 30]) (.seq (compareCode.rename (low (by decide)))
  (.seq (opsCode [.copy 12 2,.copy 10 26,.copy 8 28]) (.seq ((WitnessProbeMachine.readAt 8 11).rename (low (by decide)))
    (.branch 11 (.op (.copy 2 12)) (.op (.clear 2))))))
def test : Code 34 := .seq untouched activity
def testCost (n m quota : ℕ) := UntouchedRowsMachine.budget n m+5*quota+4*B n m+48

theorem untouched_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool)
    (T : Finset ℕ) (y : ℕ) (s : Store 34) (hin : Tables a R rev s) (hT : MaskAt (s 27) T (B n a.edges.length))
    (hy : s 26 = Data.unary y) :
    let U := a.neighbors R rev y \ T
    ∃ out c, Exec untouched s out c ∧ c ≤ UntouchedRowsMachine.budget n a.edges.length+12 ∧
      out 9 = Data.list ((sortRows U).map Data.unary) ∧ out 1 = Data.unary U.card := by
  obtain ⟨bs,hbs,_,rep⟩ := hT
  let d := opsRun untouchedSetup s
  have hd : Exec (opsCode untouchedSetup) s d 11 := opsCode_exec ..
  have h : UntouchedRowsMachine.Inputs a R rev y bs (d ∘ low (by decide)) := by
    constructor <;> simp [d,untouchedSetup,opsRun,Op.apply,Function.comp_apply,low,hin.cols,hin.rows,hin.live,hbs,hy]
  obtain ⟨v,c,hv,hc,v9,v1⟩ := UntouchedRowsMachine.code_exec a R hr rev y T bs rep _ h
  obtain ⟨out,ho,r⟩ := hv.rename _ (low_inj _) d rfl
  exact ⟨out,_,Exec.seq hd ho,by omega,(congrFun r 9).trans v9,(congrFun r 1).trans v1⟩

theorem activity_exec (quota count y limit : ℕ) (A : Finset ℕ) (s : Store 34) (hq : s 30 = Data.unary quota)
    (hc : s 1 = Data.unary count) (hy : s 26 = Data.unary y) (hA : MaskAt (s 28) A limit) :
    ∃ out c, Exec activity s out c ∧ c ≤ 5*quota+4*y+34 ∧ out 2 = Data.bit (decide (y∉A ∧ quota<count)) ∧ out 11 = Data.bit (decide (y∈A)) := by
  obtain ⟨bs,hbs,_,rep⟩ := hA
  let d := opsRun [.copy 0 30] s
  have hd : Exec (opsCode [.copy 0 30]) s d 3 := opsCode_exec ..
  obtain ⟨v,c,hv,hc',v2,_⟩ := compareCode_exec quota count (d ∘ low (by decide))
    (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hq]) hc
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  have g2 : g 2 = Data.bit (decide (quota<count)) := (congrFun r 2).trans v2
  have e := Exec.seq hd hg
  let f := opsRun [.copy 12 2,.copy 10 26,.copy 8 28] g
  have hf : Exec (opsCode [.copy 12 2,.copy 10 26,.copy 8 28]) g f 7 := opsCode_exec ..
  obtain ⟨v,hv,v11⟩ := WitnessProbeMachine.read_exec 8 11 (by decide) y (bs.map Data.bit) (f ∘ low (by decide))
    (by simpa [f,opsRun,Op.apply,Function.comp_apply,low] using (e.frame 26 (by decide)).trans hy)
    (by simpa [f,opsRun,Op.apply,Function.comp_apply,low] using (e.frame 28 (by decide)).trans hbs)
  obtain ⟨b,hb,r⟩ := hv.rename _ (low_inj _) f rfl
  have b11 := (congrFun r 11).trans (v11.trans (PredecessorColumnMachine.lookup_bit _ _ rep _))
  have b12 : b 12 = Data.bit (decide (quota<count)) := (hb.frame 12 (by decide)).trans (by simp [f,opsRun,Op.apply,g2])
  obtain ⟨out,ho,h2⟩ : ∃ out, Exec (.branch 11 (.op (.copy 2 12)) (.op (.clear 2))) b out 2 ∧
      out 2 = Data.bit (decide (y∉A ∧ quota<count)) := by
    by_cases ha : y∈A
    · exact ⟨_,Exec.branch_pair (by simpa [ha,Data.bit] using b11) (Exec.op _ _),by simp [Op.apply,ha,Data.bit]⟩
    · exact ⟨_,Exec.branch_nil (by simpa [ha,Data.bit] using b11) (Exec.op _ _),by simp [Op.apply,ha,b12]⟩
  exact ⟨out,_,Exec.seq hd (Exec.seq hg (Exec.seq hf (Exec.seq hb ho))),by omega,h2,(ho.frame 11 (by decide)).trans b11⟩

theorem test_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (quota y : ℕ)
    (A T : Finset ℕ) (s : Store 34) (hin : Tables a R rev s) (hy : s 26 = Data.unary y) (hq : s 30 = Data.unary quota)
    (hT : MaskAt (s 27) T (B n a.edges.length)) (hA : MaskAt (s 28) A (B n a.edges.length)) (bound : y≤B n a.edges.length) :
    let U := a.neighbors R rev y \ T
    let p := a.layout R hr rev quota
    ∃ out c, Exec test s out c ∧ c ≤ testCost n a.edges.length quota ∧
      out 9 = Data.list ((sortRows U).map Data.unary) ∧ out 2 = Data.bit (decide (p.active A T y)) ∧ out 11 = Data.bit (decide (y∈A)) := by
  obtain ⟨g,c,hg,hc,g9,g1⟩ := untouched_exec a R hr rev T y s hin hT hy
  obtain ⟨out,l,ho,hl,h2,h11⟩ := activity_exec quota _ y _ A g ((hg.frame 30 (by decide)).trans hq) g1
    ((hg.frame 26 (by decide)).trans hy) (hg.frame 28 (by decide) ▸ hA)
  exact ⟨out,_,Exec.seq hg ho,by unfold testCost; omega,(ho.frame 9 (by decide)).trans g9,h2,h11⟩

end OptimalSorting.TraversalStepMachine
