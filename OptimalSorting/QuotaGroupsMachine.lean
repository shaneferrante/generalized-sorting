import OptimalSorting.QuotaPartitionMachine

namespace OptimalSorting.QuotaGroupsMachine
open Finset GeneralizedSorting.Machine SearchProgram.Layout QuotaPartitionMachine
def low : Fin 21 → Fin 24 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide
def data (xs : List ℕ) := Data.list (xs.map Data.unary)
def setup : List (Op 24) := [.left 18 21,.right 21 21,.copy 14 22]
def push : List (Op 24) := [.copy 22 19,.pair 23 20 23]
def body : Code 24 := .seq (opsCode setup) (.seq (QuotaPartitionMachine.code.rename low) (opsCode push))
def loop : Code 24 := .loop 21 body
def code : Code 24 := .seq (.op (.clear 23)) (.seq loop (.op (.pair 23 22 23)))
def unitCost (limit m : ℕ) := QuotaPartitionMachine.budget limit m m+15
def budget (limit m count : ℕ) := count*unitCost limit m+5

theorem loop_exec (ls : List (Finset ℕ)) (U : Finset ℕ) (limit m : ℕ) (hU : U.card≤m) (bu : ∀ u∈U, u≤limit)
    (hL : ∀ L∈ls, L.card≤m ∧ ∀ u∈L, u≤limit) (acc : List Data) (s : Store 24)
    (h21 : s 21 = Data.list (ls.map rowData)) (h22 : s 22 = rowData U) (h23 : s 23 = Data.list acc) :
    ∃ out c, Exec loop s out c ∧ c≤ls.length*unitCost limit m+1 ∧
      Data.pair (out 22) (out 23) = Data.list (((QuotaGroups.groups U ls).map data) ++ acc) := by
  induction ls generalizing s U acc with
  | nil => exact ⟨s,_,Exec.loop_nil h21,by simp,by simp [QuotaGroups.groups,h22,h23,rowData,data,Data.list]⟩
  | cons L ls ih =>
    let d := opsRun setup s
    have hd : Exec (opsCode setup) s d 7 := opsCode_exec ..
    have d18 : d 18 = rowData L := by simp [d,setup,opsRun,Op.apply,h21,Data.list,Data.left]
    have d21 : d 21 = Data.list (ls.map rowData) := by simp [d,setup,opsRun,Op.apply,h21,Data.list,Data.right]
    obtain ⟨hlen,bL⟩ := hL L (by simp)
    obtain ⟨v,c,hv,hc,v19,v20⟩ := QuotaPartitionMachine.code_exec U L limit bu bL (d ∘ low)
      (by simpa [d,setup,opsRun,Op.apply,Function.comp_apply,low] using h22) d18
    obtain ⟨g,hg,r⟩ := hv.rename _ low_inj d rfl
    let b := opsRun push g
    have hb : Exec (opsCode push) g b 5 := opsCode_exec ..
    have he : Exec body s b _ := Exec.seq hd (Exec.seq hg hb)
    have g23 := (hg.frame 23 (by decide)).trans ((hd.frame 23 (by decide)).trans h23)
    obtain ⟨out,k,ho,hk,hout⟩ := ih (U \ L) ((card_le_card sdiff_subset).trans hU) (fun u hu => bu _ (mem_sdiff.mp hu).1)
      (fun z hz => hL _ (.tail _ hz)) (rowData (U∩L)::acc) b ((hb.frame 21 (by decide)).trans ((hg.frame 21 (by decide)).trans d21))
      (by simpa [b,push,opsRun,Op.apply] using (congrFun r 19).trans v19)
      (by simpa [b,push,opsRun,Op.apply,g23,Data.list] using congrArg (fun z => Data.pair z (Data.list acc)) ((congrFun r 20).trans v20))
    have hm : QuotaPartitionMachine.budget limit U.card L.card ≤ QuotaPartitionMachine.budget limit m m := by
      unfold QuotaPartitionMachine.budget; gcongr
    exact ⟨out,_,Exec.loop_pair h21 he ho,by unfold unitCost at *; rw [List.length_cons,Nat.succ_mul ls.length]; omega,
      by simpa [QuotaGroups.groups,data,rowData] using hout⟩

theorem code_exec (ls : List (Finset ℕ)) (U : Finset ℕ) (limit m : ℕ) (hU : U.card≤m) (bu : ∀ u∈U, u≤limit)
    (hL : ∀ L∈ls, L.card≤m ∧ ∀ u∈L, u≤limit) (s : Store 24) (h21 : s 21 = Data.list (ls.map rowData)) (h22 : s 22 = rowData U) :
    ∃ out c, Exec code s out c ∧ c≤budget limit m ls.length ∧ out 23 = Data.list ((QuotaGroups.groups U ls).map data) := by
  let d := (Op.clear (23 : Fin 24)).apply s
  have hd : Exec (.op (.clear 23)) s d 1 := Exec.op _ _
  obtain ⟨g,c,hg,hc,hpair⟩ := loop_exec ls U limit m hU bu hL [] d h21 h22 rfl
  exact ⟨_,_,Exec.seq hd (Exec.seq hg (Exec.op (.pair 23 22 23) g)),by unfold budget; omega,
    by simpa [Op.apply] using hpair⟩

end OptimalSorting.QuotaGroupsMachine
