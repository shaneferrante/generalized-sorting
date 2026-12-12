import OptimalSorting.QueryListMachine
import OptimalSorting.SplitMachine
import GeneralizedSorting.MachineKnowledgeUpdate

/-! Construct a directed membership matrix from a list of endpoint pairs.
The same scan accepts canonical physical edges and oriented predictions. -/
namespace OptimalSorting.EdgeMatrixMachine
open Model Finset GeneralizedSorting.Machine
variable {n : ℕ}

def low {r : ℕ} (h : r≤26) : Fin r → Fin 26 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤26) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 26 => j.val) e)

def extract : List (Op 26) := [.left 25 24,.right 24 24,.left 13 25,.right 14 25]
def insertOne : Code 26 := .seq (opsCode extract) (knowledgeInsertCode.rename (low (by decide)))
def code : Code 26 := .seq QueryListMachine.emptyCode (.loop 24 insertOne)
def matrix (S : Finset (Arc n)) := columnsData (directedColumns S)
def arcList (xs : List (Arc n)) := Data.list (xs.map SplitMachine.arcData)

theorem scan (xs : List (Arc n)) (S : Finset (Arc n)) (s : Store 26)
    (hs : s 8=matrix S) (hx : s 24=arcList xs) :
    ∃ t c, Exec (.loop 24 insertOne) s t c ∧ c≤xs.length*(32*n+58)+1 ∧
      t 8=matrix (xs.toFinset∪S) := by
  induction xs generalizing S s with
  | nil => exact ⟨s,1,Exec.loop_nil hx,by simp,by simpa using hs⟩
  | cons p xs ih =>
    let d := opsRun extract s
    have hd : Exec (opsCode extract) s d 9 := opsCode_exec ..
    have h13 : d 13=Data.unary p.1.val := by
      simp [d,extract,opsRun,Op.apply,hx,arcList,Data.list,Data.left,Data.right,SplitMachine.arcData]
    have h14 : d 14=Data.unary p.2.val := by
      simp [d,extract,opsRun,Op.apply,hx,arcList,Data.list,Data.left,Data.right,SplitMachine.arcData]
    obtain ⟨u,hu,u8⟩ := knowledgeInsertCode_exec S p.1 p.2 (d ∘ low (by decide)) hs h13 h14
    obtain ⟨v,hv,r⟩ := hu.rename _ (low_inj _) d rfl
    have v24 : v 24=arcList xs := (hv.frame 24 (by decide)).trans (by
      simp [d,extract,opsRun,Op.apply,hx,arcList,Data.list,Data.right])
    obtain ⟨t,k,ht,hk,t8⟩ := ih (insert p S) v ((congrFun r 8).trans u8) v24
    have bound := knowledgeInsertCode_bound p.1 p.2
    exact ⟨t,_,Exec.loop_pair hx (Exec.seq hd hv) ht,by rw [List.length_cons,Nat.succ_mul xs.length]; omega,
      by simpa [union_insert,insert_union] using t8⟩

theorem code_exec (xs : List (Arc n)) (s : Store 26) (hn : s 23=Data.unary n) (hx : s 24=arcList xs) :
    ∃ t c, Exec code s t c ∧ c≤4*n+9+xs.length*(32*n+58) ∧ t 8=matrix xs.toFinset := by
  obtain ⟨d,hd,d8⟩ := QueryListMachine.empty_code s hn
  obtain ⟨t,k,ht,hk,t8⟩ := scan xs ∅ d d8 ((hd.frame 24 (by decide)).trans hx)
  exact ⟨t,_,Exec.seq hd ht,by omega,by simpa using t8⟩

end OptimalSorting.EdgeMatrixMachine
