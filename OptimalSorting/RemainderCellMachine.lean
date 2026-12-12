import OptimalSorting.QuotaTakeMachine
import OptimalSorting.ReplayReportRAM

namespace OptimalSorting.RemainderCellMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine SearchProgram.Layout TraversalStepMachine SparseMark
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤34) : Fin r → Fin 34 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤34) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 34 => j.val) e)

structure Inputs (a : Incidences.Array G) (R : Finset ℕ) (rev : Bool) (q : ℕ) (r : Report) (s : Store 34) : Prop where
  rows : s 24 = SplitMachine.table a rev
  cols : s 25 = SplitMachine.table a (!rev)
  live : s 26 = liveMask a R
  labels : s 27 = Data.list (r.labels.map QuotaPartitionMachine.rowData)
  selected : MaskAt (s 28) r.selected (B n a.edges.length)
  quotaVal : s 29 = Data.unary q

def labelBounds (limit m : ℕ) (r : Report) := ∀ L∈r.labels, L.card≤m ∧ ∀ u∈L,u≤limit

theorem report_bounds (a : Incidences.Array G) (R I S : Finset ℕ) (hr : R⊆a.allSlots)
    (rev : Bool) (quota : ℕ) (h : Hidden G) :
    labelBounds (B n a.edges.length) a.edges.length ⟨S,(ReplayReportMachine.result a R I S hr rev quota h).1⟩ := by
  intro L hl
  let p := a.layout R hr rev quota
  obtain ⟨y,_,hy⟩ := (CanonicalReplay.bounded p h (CrossTableMachine.learned p I h) I S S.card ∅ ∅).2 L hl
  exact ⟨(card_le_card hy).trans (UntouchedRowsMachine.row_count a R hr rev y),fun u hu => UntouchedRowsMachine.row_bound a R hr rev y u (hy hu)⟩

def neighbors : Code 34 := .seq (opsCode [.copy 18 25,.copy 19 24,.copy 20 26,.clear 21,.copy 10 31])
  (UntouchedRowsMachine.code.rename (low (by decide)))
def groupRows : Code 34 := .seq (opsCode [.copy 22 9,.copy 21 27]) (QuotaGroupsMachine.code.rename (low (by decide)))
def take : Code 34 := .seq (opsCode [.copy 11 23,.copy 8 30,.copy 10 29]) (.seq (QuotaTakeMachine.code.rename (low (by decide)))
  (.branch 9 (opsCode [.clear 33,.pair 33 33 33]) (.op (.clear 33))))
def quotaTest : Code 34 := .seq neighbors (.seq groupRows take)
def quotaCost (n m count : ℕ) := UntouchedRowsMachine.budget n m+QuotaGroupsMachine.budget (B n m) m count+
  (count+1)*8+m*(7*B n m+27)+40

set_option maxRecDepth 20000 in
theorem quota_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (q y u : ℕ) (report : Report)
    (bounds : labelBounds (B n a.edges.length) a.edges.length report) (s : Store 34) (hin : Inputs a R rev q report s)
    (h30 : s 30 = Data.unary u) (h31 : s 31 = Data.unary y) :
    ∃ out c, Exec quotaTest s out c ∧ c≤quotaCost n a.edges.length report.labels.length ∧
      out 33 = Data.bit (decide (u∉layerQuota q (a.neighbors R rev y) report.labels)) := by
  let U := a.neighbors R rev y
  let op1 : List (Op 34) := [.copy 18 25,.copy 19 24,.copy 20 26,.clear 21,.copy 10 31]
  let d := opsRun op1 s
  have hd : Exec (opsCode op1) s d 11 := opsCode_exec ..
  have hi : UntouchedRowsMachine.Inputs a R rev y [] (d ∘ low (by decide)) := by
    constructor <;> simp [d,op1,opsRun,Op.apply,Function.comp_apply,low,hin.rows,hin.cols,hin.live,h31,bitmap,Data.list]
  obtain ⟨v,c,hv,hc,v9,_⟩ := UntouchedRowsMachine.code_exec a R hr rev y ∅ [] (by intro j; simp [atIndex]) _ hi
  obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
  have g9 : g 9 = QuotaPartitionMachine.rowData U := (congrFun r 9).trans (by simpa [QuotaPartitionMachine.rowData,U] using v9)
  have hne : Exec neighbors s g _ := Exec.seq hd hg
  let b := opsRun [.copy 22 9,.copy 21 27] g
  have hb : Exec (opsCode [.copy 22 9,.copy 21 27]) g b 5 := opsCode_exec ..
  have hU := UntouchedRowsMachine.row_count a R hr rev y
  obtain ⟨v,l,hv,hl,v23⟩ := QuotaGroupsMachine.code_exec report.labels U (B n a.edges.length) a.edges.length hU
    (UntouchedRowsMachine.row_bound a R hr rev y) bounds (b ∘ low (by decide))
    (by simpa [b,opsRun,Op.apply,Function.comp_apply,low] using (hne.frame 27 (by decide)).trans hin.labels)
    (by simp [b,opsRun,Op.apply,Function.comp_apply,low,g9])
  obtain ⟨f,hf,r⟩ := hv.rename _ (low_inj _) b rfl
  have hgr : Exec groupRows g f _ := Exec.seq hb hf
  have he := Exec.seq hne hgr
  let b := opsRun [.copy 11 23,.copy 8 30,.copy 10 29] f
  have hb : Exec (opsCode [.copy 11 23,.copy 8 30,.copy 10 29]) f b 7 := opsCode_exec ..
  obtain ⟨v,k,hv,hk,v9⟩ := QuotaTakeMachine.code_exec U report.labels q u _ (UntouchedRowsMachine.row_bound a R hr rev y) (b ∘ low (by decide))
    (by simpa [b,opsRun,Op.apply,Function.comp_apply,low] using (congrFun r 23).trans v23)
    (by simpa [b,opsRun,Op.apply,Function.comp_apply,low] using (he.frame 30 (by decide)).trans h30)
    (by simpa [b,opsRun,Op.apply,Function.comp_apply,low] using (he.frame 29 (by decide)).trans hin.quotaVal)
  obtain ⟨z,hz,r⟩ := hv.rename _ (low_inj _) b rfl
  have z9 : z 9 = Data.bit (decide (u∈layerQuota q U report.labels)) := (congrFun r 9).trans v9
  obtain ⟨out,v,ho,hv,h33⟩ : ∃ out v, Exec (.branch 9 (opsCode [.clear 33,.pair 33 33 33]) (.op (.clear 33))) z out v ∧ v≤6 ∧
      out 33 = Data.bit (decide (u∉layerQuota q U report.labels)) := by
    by_cases hmem : u∈layerQuota q U report.labels
    · exact ⟨_,_,Exec.branch_pair (by simpa [hmem,Data.bit] using z9) (Exec.op _ z),by decide,by simp [Op.apply,hmem,Data.bit]⟩
    · exact ⟨_,_,Exec.branch_nil (by simpa [hmem,Data.bit] using z9) (opsCode_exec _ z),by decide,by simp [opsRun,Op.apply,hmem,Data.bit]⟩
  have hmul := Nat.mul_le_mul_right (7*B n a.edges.length+27) hU
  change U.card*(7*B n a.edges.length+27)≤_ at hmul
  change k≤(report.labels.length+1)*8+U.card*(7*B n a.edges.length+27)+3 at hk
  exact ⟨out,_,Exec.seq hne (Exec.seq hgr (Exec.seq hb (Exec.seq hz ho))),by unfold quotaCost; omega,h33⟩

def lookup : Code 34 := .seq (opsCode [.copy 8 28,.copy 10 31]) ((WitnessProbeMachine.readAt 8 11).rename (low (by decide)))
def liveCell : Code 34 := .seq lookup (.branch 11 quotaTest (.op (.clear 33)))
def code : Code 34 := .branch 32 (.op (.clear 33)) liveCell
def budget (n m count : ℕ) := quotaCost n m count+4*B n m+21

set_option maxRecDepth 20000 in
theorem code_exec (a : Incidences.Array G) (R : Finset ℕ) (hr : R⊆a.allSlots) (rev : Bool) (q j : ℕ) (hj : j∈a.allSlots) (report : Report)
    (bounds : labelBounds (B n a.edges.length) a.edges.length report) (s : Store 34) (hin : Inputs a R rev q report s)
    (h30 : s 30 = Data.unary (a.code rev j)) (h31 : s 31 = Data.unary (a.code (!rev) j)) (h32 : s 32 = Data.bit (decide (j∈R))) :
    ∃ out c, Exec code s out c ∧ c≤budget n a.edges.length report.labels.length ∧ out 33 = Data.bit (decide (j∈a.remainder R rev q report)) := by
  by_cases hR : j∈R
  · have hok : s 32 = .pair .nil .nil := by simpa [hR,Data.bit] using h32
    obtain ⟨bs,hbs,_,rep⟩ := hin.selected
    let y := a.code (!rev) j
    let d := opsRun [.copy 8 28,.copy 10 31] s
    have hd : Exec (opsCode [.copy 8 28,.copy 10 31]) s d 5 := opsCode_exec ..
    obtain ⟨v,hv,v11⟩ := WitnessProbeMachine.read_exec 8 11 (by decide) y (bs.map Data.bit) (d ∘ low (by decide))
      (by simp [d,opsRun,Op.apply,Function.comp_apply,low,y,h31]) (by simp [d,opsRun,Op.apply,Function.comp_apply,low,hbs,bitmap])
    obtain ⟨g,hg,r⟩ := hv.rename _ (low_inj _) d rfl
    have he : Exec lookup s g _ := Exec.seq hd hg
    have g11 := (congrFun r 11).trans (v11.trans (PredecessorColumnMachine.lookup_bit _ _ rep _))
    have hb : y≤B n a.edges.length := SplitMachine.identifier_bound _ _ (mem_range.mp hj)
    by_cases hy : y∈report.selected
    · exact ⟨_,_,Exec.branch_pair hok (Exec.seq he (Exec.branch_pair (by simpa [hy,Data.bit] using g11) (Exec.op (.clear 33) g))),
        by unfold budget; omega,by simp [Op.apply,Array.remainder,← show y=a.code (!rev) j from rfl,hy,Data.bit]⟩
    · have gg : Inputs a R rev q report g := ⟨(he.frame 24 (by decide)).trans hin.rows,(he.frame 25 (by decide)).trans hin.cols,
        (he.frame 26 (by decide)).trans hin.live,(he.frame 27 (by decide)).trans hin.labels,he.frame 28 (by decide) ▸ hin.selected,
        (he.frame 29 (by decide)).trans hin.quotaVal⟩
      obtain ⟨out,c,ho,hc,hout⟩ := quota_exec a R hr rev q y (a.code rev j) report bounds g gg
        ((he.frame 30 (by decide)).trans h30) ((he.frame 31 (by decide)).trans h31)
      exact ⟨out,_,Exec.branch_pair hok (Exec.seq he (Exec.branch_nil (by simpa [hy,Data.bit] using g11) ho)),by unfold budget; omega,
        by simpa [Array.remainder,hR,← show y=a.code (!rev) j from rfl,hy] using hout⟩
  · exact ⟨_,_,Exec.branch_nil (by simpa [hR,Data.bit] using h32) (Exec.op (.clear 33) s),by unfold budget; omega,
      by simp [Op.apply,Array.remainder,hR,Data.bit]⟩

end OptimalSorting.RemainderCellMachine
