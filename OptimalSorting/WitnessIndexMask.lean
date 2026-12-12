import OptimalSorting.WitnessFilterMachine

namespace OptimalSorting.WitnessIndexMask
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine SparseMark
open PhysicalCellMachine SearchProgram.Layout
variable {n : ℕ} {G : Graph n}

def bits (m : ℕ) (S : Finset ℕ) := (List.range m).map fun j => decide (j∈S)
theorem bit_at (m : ℕ) (S : Finset ℕ) (j : ℕ) : atIndex (bits m S) j = decide (j<m ∧ j∈S) := by
  by_cases h : j<m <;> simp [atIndex,bits,h]

theorem set_eq (m j : ℕ) (hj : j<m) (S : Finset ℕ) : set j (bits m S) = bits m (insert j S) := by
  apply List.ext_getElem
  · simp [set_length,bits]; omega
  · intro i h₁ h₂
    have hi : i<m := by simpa [bits] using h₂
    have he := set_spec (bits m S) j i
    rw [atIndex,List.getElem?_eq_getElem h₁,Option.getD_some,bit_at] at he
    simpa [bits,hi] using he

theorem blank (m : ℕ) : bitmap (bits m ∅) = Data.unary m := by
  have he : bits m ∅ = List.replicate m false := by apply List.ext_getElem <;> simp [bits]
  rw [he]; clear he
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ]; exact congrArg (Data.pair .nil) ih

def low {r : ℕ} (h : r≤14) : Fin r → Fin 14 := Fin.castLE h
theorem low_inj {r : ℕ} (hr : r≤14) : Function.Injective (low hr) :=
  fun _ _ he => Fin.ext (congrArg (fun j : Fin 14 => j.val) he)
def body : Code 14 := .seq (opsCode [.left 0 6,.right 6 6]) (writeCode.rename (low (by decide)))
def loop : Code 14 := .loop 6 body
def init : Code 14 := .seq (lengthCode.rename (low (by decide))) (opsCode [.clear 2,.pair 2 2 2])
def code : Code 14 := .seq init loop

theorem loop_exec (m : ℕ) (js : List ℕ) (bound : ∀ j∈js, j<m) (S : Finset ℕ) (s : Store 14)
    (h1 : s 1 = bitmap (bits m S)) (h2 : s 2 = Data.bit true) (h6 : s 6 = Data.list (js.map Data.unary)) :
    ∃ out c, Exec loop s out c ∧ c ≤ js.length*(14*m+16)+1 ∧ out 1 = bitmap (bits m (S ∪ js.toFinset)) := by
  induction js generalizing S s with
  | nil => exact ⟨s,1,Exec.loop_nil h6,by simp,by simpa using h1⟩
  | cons j js ih =>
    let d := opsRun [.left 0 6,.right 6 6] s
    have hd : Exec (opsCode [.left 0 6,.right 6 6]) s d 5 := opsCode_exec ..
    obtain ⟨u,hu,hu1⟩ := write_exec j (bits m S) (d ∘ low (by decide))
      (by simp [d,opsRun,Op.apply,h6,Data.list,Data.left,low,Function.comp_apply])
      ((hd.frame 1 (by decide)).trans h1) ((hd.frame 2 (by decide)).trans h2)
    obtain ⟨b,hb,rep⟩ := hu.rename _ (low_inj _) d rfl
    have he : Exec body s b (1+5+(14*j+9)) := Exec.seq hd hb
    have hj := bound j (by simp)
    obtain ⟨out,v,ho,hv,ho1⟩ := ih (fun z hz => bound z (.tail _ hz)) (insert j S) b
      (by simpa only [set_eq m j hj S] using (congrFun rep 1).trans hu1) ((he.frame 2 (by decide)).trans h2)
      ((hb.frame 6 (by decide)).trans (by simp [d,opsRun,Op.apply,h6,Data.list,Data.right]))
    exact ⟨out,_,Exec.loop_pair h6 he ho,by rw [List.length_cons,Nat.succ_mul js.length]; omega,by simpa using ho1⟩

def budget (m count : ℕ) := 4*m+count*(14*m+16)+13

theorem code_exec (a : Incidences.Array G) (I : Finset ℕ) (hI : I⊆a.allSlots) (s : Store 14)
    (side : Bool) (h0 : s 0 = SplitMachine.table a side) (h6 : s 6 = Data.list ((sortRows I).map Data.unary)) :
    ∃ out c, Exec code s out c ∧ c ≤ budget a.edges.length I.card ∧ out 1 = liveMask a I := by
  let m := a.edges.length
  let values := (List.range m).map fun j => Data.unary (a.code side j)
  obtain ⟨u,hu,hu1,_⟩ := lengthCode_exec values (s ∘ low (by decide)) h0
  obtain ⟨b,hb,rep⟩ := hu.rename _ (low_inj _) s rfl
  let d := opsRun [.clear 2,.pair 2 2 2] b
  have hd : Exec (opsCode [.clear 2,.pair 2 2 2]) b d 5 := opsCode_exec ..
  have he := Exec.seq hb hd
  obtain ⟨out,c,ho,hc,ho1⟩ := loop_exec m (sortRows I) (fun j hj => mem_range.mp (hI ((mem_sort _).mp hj))) ∅ d
    ((hd.frame 1 (by decide)).trans (by simpa [values,blank] using (congrFun rep 1).trans hu1))
    rfl ((he.frame 6 (by decide)).trans h6)
  refine ⟨out,_,Exec.seq he ho,?_,?_⟩
  · simp only [values,List.length_map,List.length_range,sortRows,length_sort] at hc ⊢; unfold budget; dsimp only [m] at *; omega
  · simpa only [sortRows,sort_toFinset,empty_union,liveMask,CellScanMachine.listData,bitmap,bits,List.map_map,Function.comp_def,m] using ho1

end OptimalSorting.WitnessIndexMask
