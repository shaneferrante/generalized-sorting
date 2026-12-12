import OptimalSorting.SearchPrecedence
import OptimalSorting.LabelBitmapMachine

namespace OptimalSorting.PredecessorColumnMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
open PhysicalCellMachine SparseMark WitnessFilterMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def mark : Code 14 := .seq (opsCode [.copy 0 12,.copy 1 13,.clear 2,.pair 2 2 2]) (.seq
  (writeCode.rename (WitnessIndexMask.low (by decide))) (.op (.copy 13 1)))
def test : Code 14 := .seq (opsCode [.left 10 7,.right 7 7]) (.seq (WitnessProbeMachine.readAt 9 12)
  (.seq (WitnessProbeMachine.readAt 6 10) (WitnessProbeMachine.readAt 8 11)))
def body : Code 14 := .seq test (.branch 11 .skip mark)
def loop : Code 14 := .loop 7 body

theorem lookup_bit (bs : List Bool) (T : Finset ℕ) (rep : Represents bs T) (i : ℕ) :
    (bs.map Data.bit)[i]?.getD .nil = Data.bit (decide (i∈T)) := by
  have h := rep i
  cases hb : bs[i]? with
  | none =>
    have hn : i∉T := by simpa [atIndex,hb] using h.symm
    simp [hb,hn,Data.bit]
  | some b =>
    cases b with
    | false =>
      have hn : i∉T := by simpa [atIndex,hb] using h.symm
      simp [hb,hn]
    | true =>
      have ht : i∈T := h.mp (by simp [atIndex,hb])
      simp [ht,hb]

theorem mark_exec (M key : ℕ) (S : Finset ℕ) (hk : key<M) (s : Store 14) (h12 : s 12 = Data.unary key)
    (h13 : s 13 = bitmap (WitnessIndexMask.bits M S)) :
    ∃ out, Exec mark s out (14*key+21) ∧ out 13 = bitmap (WitnessIndexMask.bits M (insert key S)) := by
  let d := opsRun [.copy 0 12,.copy 1 13,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.copy 0 12,.copy 1 13,.clear 2,.pair 2 2 2]) s d 9 := opsCode_exec ..
  obtain ⟨u,hu,hu1⟩ := write_exec key (WitnessIndexMask.bits M S) (d ∘ WitnessIndexMask.low (by decide))
    (by simp [d,opsRun,Op.apply,h12,WitnessIndexMask.low,Function.comp_apply])
    (by simp [d,opsRun,Op.apply,h13,WitnessIndexMask.low,Function.comp_apply]) rfl
  obtain ⟨g,hg,r⟩ := hu.rename _ (WitnessIndexMask.low_inj _) d rfl
  refine ⟨(Op.copy (13 : Fin 14) 1).apply g,?_,by simpa [Op.apply,WitnessIndexMask.set_eq M key hk] using (congrFun r 1).trans hu1⟩
  convert Exec.seq hd (Exec.seq hg (Exec.op (.copy 13 1) g)) using 1; omega

theorem test_exec (a : Incidences.Array G) (rev : Bool) (j : ℕ) (hj : j∈a.allSlots) (js : List ℕ)
    (bs : List Bool) (T : Finset ℕ) (rep : Represents bs T) (s : Store 14)
    (h6 : s 6 = SplitMachine.table a rev) (h7 : s 7 = Data.list ((j::js).map Data.unary)) (h8 : s 8 = bitmap bs)
    (h9 : s 9 = SplitMachine.table a (!rev)) :
    ∃ out c, Exec test s out c ∧ c ≤ 8*j+4*(a.code rev j)+41 ∧ out 7 = Data.list (js.map Data.unary) ∧
      out 11 = Data.bit (decide (a.code rev j∈T)) ∧ out 12 = Data.unary (a.code (!rev) j) := by
  let d := opsRun [.left 10 7,.right 7 7] s
  have hd : Exec (opsCode [.left 10 7,.right 7 7]) s d 5 := opsCode_exec ..
  have hj' := mem_range.mp hj
  have h10 : d 10 = Data.unary j := by simp [d,opsRun,Op.apply,h7,Data.left,Data.list]
  obtain ⟨g,hg,h12⟩ := WitnessProbeMachine.read_exec 9 12 (by decide) j ((List.range a.edges.length).map fun z => Data.unary (a.code (!rev) z))
    d h10 ((hd.frame 9 (by decide)).trans h9)
  obtain ⟨b,hb,hr⟩ := WitnessProbeMachine.read_exec 6 10 (by decide) j ((List.range a.edges.length).map fun z => Data.unary (a.code rev z)) g
    ((hg.frame 10 (by decide)).trans h10) ((hg.frame 6 (by decide)).trans ((hd.frame 6 (by decide)).trans h6))
  rw [WitnessProbeMachine.range_read,if_pos hj'] at hr h12
  obtain ⟨out,ho,h11⟩ := WitnessProbeMachine.read_exec 8 11 (by decide) (a.code rev j) (bs.map Data.bit) b hr
    ((hb.frame 8 (by decide)).trans ((hg.frame 8 (by decide)).trans ((hd.frame 8 (by decide)).trans h8)))
  have he := Exec.seq hg (Exec.seq hb ho)
  exact ⟨out,_,Exec.seq hd he,by omega,(he.frame 7 (by decide)).trans (by simp [d,opsRun,Op.apply,h7,Data.list,Data.right]),
    h11.trans (lookup_bit _ _ rep _),(ho.frame 12 (by decide)).trans ((hb.frame 12 (by decide)).trans h12)⟩

def parents (a : Incidences.Array G) (rev : Bool) (T : Finset ℕ) (I : Finset ℕ) :=
  (I.filter fun j => a.code rev j ∈ T).image (a.code (!rev))
def oneCost (n m : ℕ) := 8*m+18*(n+m+1)^2+66

theorem loop_exec (a : Incidences.Array G) (rev : Bool) (js : List ℕ) (valid : js.toFinset⊆a.allSlots)
    (M : ℕ) (bound : ∀ j∈js, a.code (!rev) j < M) (bs : List Bool) (T : Finset ℕ) (rep : Represents bs T)
    (S : Finset ℕ) (s : Store 14) (h6 : s 6 = SplitMachine.table a rev) (h7 : s 7 = Data.list (js.map Data.unary))
    (h8 : s 8 = bitmap bs) (h9 : s 9 = SplitMachine.table a (!rev)) (h13 : s 13 = bitmap (WitnessIndexMask.bits M S)) :
    ∃ out c, Exec loop s out c ∧ c ≤ js.length*oneCost n a.edges.length+1 ∧
      out 13 = bitmap (WitnessIndexMask.bits M (S ∪ parents a rev T js.toFinset)) := by
  induction js generalizing S s with
  | nil => exact ⟨s,1,Exec.loop_nil h7,by simp,by simpa [parents] using h13⟩
  | cons j js ih =>
    have hj := valid (by simp : j∈(j::js).toFinset)
    obtain ⟨d,c,hd,hc,d7,d11,d12⟩ := test_exec a rev j hj js bs T rep s h6 h7 h8 h9
    let col := a.code (!rev) j
    let S1 := if a.code rev j ∈ T then insert col S else S
    have d13 := (hd.frame 13 (by decide)).trans h13
    obtain ⟨g,v,hg,hv,g13⟩ : ∃ g v, Exec (.branch 11 .skip mark) d g v ∧ v≤14*col+22 ∧ g 13 = bitmap (WitnessIndexMask.bits M S1) := by
      by_cases hrow : a.code rev j ∈ T
      · obtain ⟨g,hg,g13⟩ := mark_exec M col S (bound j (by simp)) d d12 d13
        exact ⟨g,_,Exec.branch_pair (by simpa only [decide_eq_true hrow] using d11) hg,by omega,by simpa [S1,hrow] using g13⟩
      · exact ⟨d,_,Exec.branch_nil (by simpa only [decide_eq_false hrow] using d11) (Exec.skip d),by omega,by simpa [S1,hrow] using d13⟩
    have he : Exec body s g (1+c+v) := Exec.seq hd hg
    obtain ⟨out,l,ho,hl,hout⟩ := ih (fun z hz => valid (by simp [List.mem_toFinset.mp hz])) (fun z hz => bound z (.tail _ hz)) S1 g
      ((he.frame 6 (by decide)).trans h6) ((hg.frame 7 (by decide)).trans d7) ((he.frame 8 (by decide)).trans h8) ((he.frame 9 (by decide)).trans h9) g13
    refine ⟨out,_,Exec.loop_pair h7 he ho,?_,?_⟩
    · have hj' := mem_range.mp hj
      have hr := SplitMachine.identifier_bound a rev hj'
      have hcol : col≤(n+a.edges.length+1)^2 := SplitMachine.identifier_bound a (!rev) hj'
      simp only [oneCost,List.length_cons,Nat.succ_mul] at hl ⊢; omega
    · by_cases ht : a.code rev j∈T <;> simpa [parents,S1,col,ht,filter_insert] using hout

end OptimalSorting.PredecessorColumnMachine
