import OptimalSorting.WitnessIndexMask

namespace OptimalSorting.LabelBitmapMachine
open Finset GeneralizedSorting.Machine SparseMark WitnessFilterMachine
def code : Code 14 := .seq (opsCode [.clear 1,.clear 2,.pair 2 2 2]) WitnessIndexMask.loop

theorem loop_exec (js : List ℕ) (B : ℕ) (bound : ∀ j∈js, j≤B) (bs : List Bool) (S : Finset ℕ)
    (rep : Represents bs S) (size : bs.length≤B+1) (s : Store 14)
    (h1 : s 1 = bitmap bs) (h2 : s 2 = Data.bit true) (h6 : s 6 = Data.list (js.map Data.unary)) :
    ∃ out c final, Exec WitnessIndexMask.loop s out c ∧ c ≤ js.length*(14*B+16)+1 ∧
      out 1 = bitmap final ∧ final.length≤B+1 ∧ Represents final (S ∪ js.toFinset) := by
  induction js generalizing bs S s with
  | nil => exact ⟨s,1,bs,Exec.loop_nil h6,by simp,h1,size,by simpa using rep⟩
  | cons j js ih =>
    let d := opsRun [.left 0 6,.right 6 6] s
    have hd : Exec (opsCode [.left 0 6,.right 6 6]) s d 5 := opsCode_exec ..
    obtain ⟨u,hu,hu1⟩ := write_exec j bs (d ∘ WitnessIndexMask.low (by decide))
      (by simp [d,opsRun,Op.apply,h6,Data.list,Data.left,WitnessIndexMask.low,Function.comp_apply])
      ((hd.frame 1 (by decide)).trans h1) ((hd.frame 2 (by decide)).trans h2)
    obtain ⟨b,hb,r⟩ := hu.rename _ (WitnessIndexMask.low_inj _) d rfl
    have he : Exec WitnessIndexMask.body s b (1+5+(14*j+9)) := Exec.seq hd hb
    have hj := bound j (by simp)
    obtain ⟨out,v,final,ho,hv,hout,hlen,hset⟩ := ih (fun z hz => bound z (.tail _ hz)) (set j bs) (insert j S)
      (rep_set _ _ rep j) (by simp [set_length,size,hj]) b ((congrFun r 1).trans hu1) ((he.frame 2 (by decide)).trans h2)
      ((hb.frame 6 (by decide)).trans (by simp [d,opsRun,Op.apply,h6,Data.list,Data.right]))
    exact ⟨out,_,final,Exec.loop_pair h6 he ho,by rw [List.length_cons,Nat.succ_mul js.length]; omega,hout,hlen,by simpa using hset⟩

theorem code_exec (xs : List ℕ) (B : ℕ) (bound : ∀ j∈xs, j≤B) (s : Store 14) (h6 : s 6 = Data.list (xs.map Data.unary)) :
    ∃ out c bs, Exec code s out c ∧ c ≤ xs.length*(14*B+16)+9 ∧ out 1 = bitmap bs ∧
      bs.length ≤ B+1 ∧ Represents bs xs.toFinset := by
  let d := opsRun [.clear 1,.clear 2,.pair 2 2 2] s
  have hd : Exec (opsCode [.clear 1,.clear 2,.pair 2 2 2]) s d 7 := opsCode_exec ..
  obtain ⟨out,c,bs,ho,hc,hout,hsize,rep⟩ := loop_exec xs B bound [] ∅ (by intro j; simp [atIndex]) (by simp) d rfl rfl
    ((hd.frame 6 (by decide)).trans h6)
  exact ⟨out,_,bs,Exec.seq hd ho,by omega,hout,hsize,by simpa using rep⟩

theorem true_in_range {bs : List Bool} {S : Finset ℕ} (rep : Represents bs S) : S⊆range bs.length := by
  intro j hj
  by_contra hn
  have hle : bs.length≤j := by simpa using hn
  have hh := (rep j).mpr hj
  simp [atIndex,List.getElem?_eq_none hle] at hh

theorem bitmap_eq {bs : List Bool} {S : Finset ℕ} (rep : Represents bs S) : bs = WitnessIndexMask.bits bs.length S := by
  apply List.ext_getElem
  · simp [WitnessIndexMask.bits]
  · intro i hi _
    have hh := rep i
    rw [atIndex,List.getElem?_eq_getElem hi,Option.getD_some] at hh
    simp [WitnessIndexMask.bits]
    cases h : bs[i] <;> simp_all

end OptimalSorting.LabelBitmapMachine
