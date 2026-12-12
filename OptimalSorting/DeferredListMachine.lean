import OptimalSorting.OrdinarySequenceMachine
import OptimalSorting.SampledCoarseMachine

namespace OptimalSorting.DeferredListMachine
open Model Incidences Finset GeneralizedSorting.Machine
open CellScanMachine PhysicalCellMachine
variable {n : ℕ} {G : Graph n}

def load : List (Op 8) := [.left 6 0,.right 0 0,.left 7 2,.right 2 2]
def body : Code 8 := .seq (opsCode load) (.branch 7 (.op (.pair 3 6 3)) .skip)
def low : Fin 5 → Fin 8 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide
def code : Code 8 := .seq (.op (.clear 3)) (.seq (.loop 0 body) (.seq (.op (.clear 1)) (restoreLoop.rename low)))

theorem scan {α : Type} (data : α → Data) (drop : α → Bool) (xs : List α) (acc : List Data) (s : Store 8)
    (h0 : s 0=listData data xs) (h2 : s 2=listData (fun x => Data.bit (drop x)) xs) (h3 : s 3=Data.list acc) :
    ∃ t c, Exec (.loop 0 body) s t c ∧ c≤13*xs.length+1 ∧ t 3=Data.list (((xs.filter fun x => !(drop x)).map data).reverse++acc) := by
  induction xs generalizing s acc with
  | nil => exact ⟨s,1,Exec.loop_nil h0,by simp,by simpa using h3⟩
  | cons x xs ih =>
    let d := opsRun load s
    have hd : Exec (opsCode load) s d 9 := opsCode_exec ..
    have d0 : d 0=listData data xs := by simp [d,load,opsRun,Op.apply,h0,listData,Data.list,Data.right]
    have d2 : d 2=listData (fun x => Data.bit (drop x)) xs := by simp [d,load,opsRun,Op.apply,h2,listData,Data.list,Data.right]
    have d6 : d 6=data x := by simp [d,load,opsRun,Op.apply,h0,listData,Data.list,Data.left]
    have d7 : d 7=Data.bit (drop x) := by simp [d,load,opsRun,Op.apply,h2,listData,Data.list,Data.left]
    cases hx : drop x with
    | true =>
      have he : Exec body s d 12 := Exec.seq hd (Exec.branch_pair (by simpa [hx,Data.bit] using d7) (Exec.skip d))
      obtain ⟨t,c,ht,hc,ho⟩ := ih acc d d0 d2 h3
      exact ⟨t,_,Exec.loop_pair h0 he ht,by simp only [List.length_cons]; omega,by simpa [hx] using ho⟩
    | false =>
      let b := (Op.pair (3:Fin 8) 6 3).apply d
      have he : Exec body s b 12 := Exec.seq hd (Exec.branch_nil (by simpa [hx,Data.bit] using d7) (Exec.op _ d))
      obtain ⟨t,c,ht,hc,ho⟩ := ih (data x::acc) b d0 d2 (by simp [b,Op.apply,d6,show d 3=Data.list acc from h3,Data.list])
      exact ⟨t,_,Exec.loop_pair h0 he ht,by simp only [List.length_cons]; omega,by simpa [hx,List.append_assoc] using ho⟩

theorem code_exec {α : Type} (data : α → Data) (drop : α → Bool) (xs : List α) (s : Store 8)
    (h0 : s 0=listData data xs) (h2 : s 2=listData (fun x => Data.bit (drop x)) xs) :
    ∃ t c, Exec code s t c ∧ c≤19*xs.length+8 ∧ t 1=listData data (xs.filter fun x => !(drop x)) := by
  let d := (Op.clear (3:Fin 8)).apply s
  obtain ⟨a,c,ha,hc,h3⟩ := scan data drop xs [] d h0 h2 rfl
  let b := (Op.clear (1:Fin 8)).apply a
  let ys := (xs.filter fun x => !(drop x)).map data
  obtain ⟨u,hu,_,u1,_,_⟩ := restoreLoop_exec ys.reverse [] (b ∘ low) (by simpa [low,b,Op.apply,Function.comp_apply,ys] using h3) rfl
  obtain ⟨t,ht,r⟩ := hu.rename _ low_inj b rfl
  have hlen : ys.reverse.length≤xs.length := by simpa [ys] using List.length_filter_le (fun x => !(drop x)) xs
  exact ⟨t,_,Exec.seq (Exec.op (.clear 3) s) (Exec.seq ha (Exec.seq (Exec.op (.clear 1) a) ht)),by omega,
    (congrFun r 1).trans (by simpa [ys,listData] using u1)⟩

private instance (priority := high) : BEq (Edge G) := instBEqOfDecidableEq

theorem edgeMask (a : Incidences.Array G) (S : Finset ℕ) :
    liveMask a S = listData (fun e => Data.bit (decide (a.edges.idxOf e ∈ S))) a.edges := by
  unfold liveMask listData
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    have hj : j<a.edges.length := by simpa using h2
    simp [List.idxOf_getElem a.nodup j hj]

theorem pending_list (F : Finset (Edge G)) (pred : Edge G → Bool) (D : ℕ) (S : Finset ℕ) :
    let a := predictArray F pred D
    (edgeList F).filter (fun e => !(decide (a.edges.idxOf e∈S))) = edgeList (a.physicalSet (a.allSlots \ S)) := by
  let a := predictArray F pred D
  let pending := a.physicalSet (a.allSlots \ S)
  have hsub : pending⊆F := (filter_subset ..).trans (edgeList_set F).le
  have hmem (e : Edge G) : e∈pending ↔ e∈F ∧ a.edges.idxOf e∉S := by
    simp only [pending,Array.physicalSet,mem_filter,List.mem_toFinset,mem_sdiff,Array.allSlots,mem_range,List.idxOf_lt_length_iff]
    have he : e∈a.edges ↔ e∈F := by rw [← List.mem_toFinset,← edgeList_set F]; rfl
    tauto
  change (G.edges.attach.filter _).filter _ = G.edges.attach.filter (fun e => decide (e∈pending))
  rw [List.filter_filter]
  congr 1; funext e
  cases hf : decide (e∈F) <;> cases hs : decide (a.edges.idxOf e∈S) <;> simp_all

end OptimalSorting.DeferredListMachine
