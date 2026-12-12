import OptimalSorting.CellScanMachine

namespace OptimalSorting.SparseMark
open GeneralizedSorting.Machine

/-- Missing bitmap cells are false. Writing past the end fills the gap. -/
def prefixBits : ℕ → List Bool → List Bool
  | 0,_ => []
  | k+1,bs => bs.headD false :: prefixBits k bs.tail

def set (k : ℕ) (bs : List Bool) := prefixBits k bs ++ true :: bs.drop (k+1)
def atIndex (bs : List Bool) (j : ℕ) := bs[j]?.getD false
def bitmap (bs : List Bool) := Data.list (bs.map Data.bit)

theorem prefix_length (k : ℕ) (bs : List Bool) : (prefixBits k bs).length = k := by
  induction k generalizing bs <;> simp_all [prefixBits]

theorem set_succ (k : ℕ) (bs : List Bool) : set (k+1) bs = bs.headD false :: set k bs.tail := by
  cases bs <;> rfl

theorem set_spec (bs : List Bool) (k j : ℕ) : atIndex (set k bs) j = (decide (j=k) || atIndex bs j) := by
  induction k generalizing bs j with
  | zero => cases bs <;> cases j <;> simp [set,prefixBits,atIndex]
  | succ k ih => rw [set_succ]; cases j with
    | zero => cases bs <;> simp [atIndex]
    | succ j =>
      cases bs with
      | nil => simpa [atIndex] using ih [] j
      | cons b bs => simpa [atIndex] using ih bs j

theorem set_length (k : ℕ) (bs : List Bool) : (set k bs).length = max (k+1) bs.length := by
  simp [set,prefix_length]; omega

theorem scan_exec (k : ℕ) (bs acc : List Bool) (s : Store 5)
    (h0 : s 0 = Data.unary k) (h1 : s 1 = bitmap bs) (h3 : s 3 = bitmap acc) :
    ∃ t, Exec writeScanLoop s t (8*k+1) ∧ t 1 = bitmap (bs.drop k) ∧
      t 3 = bitmap ((prefixBits k bs).reverse ++ acc) ∧ t 2 = s 2 := by
  induction k generalizing bs acc s with
  | zero => exact ⟨s,Exec.loop_nil h0,by simpa using h1,by simpa [prefixBits] using h3,rfl⟩
  | succ k ih =>
    let a := writeScanState s
    have ha : Exec writeScanBody s a 7 := writeScanBody_exec s
    have ha0 : a 0 = Data.unary k := by simp [a,writeScanState,Op.apply,h0,Data.unary,Data.right]
    have ha1 : a 1 = bitmap bs.tail := by cases bs <;> simp [a,writeScanState,Op.apply,h1,bitmap,Data.list,Data.right]
    have ha3 : a 3 = bitmap (bs.headD false :: acc) := by
      cases bs <;> simp [a,writeScanState,Op.apply,h1,h3,bitmap,Data.list,Data.left,Data.bit]
    obtain ⟨out,ho,hout1,hout3,hout2⟩ := ih bs.tail _ a ha0 ha1 ha3
    refine ⟨out,?_,?_,by simpa [prefixBits] using hout3,hout2.trans (ha.frame 2 (by decide))⟩
    · have hh := Exec.loop_pair h0 ha ho
      convert hh using 1; omega
    · cases bs <;> simpa using hout1

theorem write_exec (k : ℕ) (bs : List Bool) (s : Store 5)
    (h0 : s 0 = Data.unary k) (h1 : s 1 = bitmap bs) (h2 : s 2 = Data.bit true) :
    ∃ t, Exec writeCode s t (14*k+9) ∧ t 1 = bitmap (set k bs) := by
  let a := (Op.clear (3 : Fin 5)).apply s
  have ha : Exec (.op (.clear 3)) s a 1 := Exec.op _ _
  obtain ⟨b,hb,hb1,hb3,hb2⟩ := scan_exec k bs [] a ((ha.frame 0 (by decide)).trans h0)
    ((ha.frame 1 (by decide)).trans h1) rfl
  let d := (Op.right (1 : Fin 5) 1).apply b
  have hd : Exec (.op (.right 1 1)) b d 1 := Exec.op _ _
  let f := (Op.pair (1 : Fin 5) 2 1).apply d
  have hf : Exec (.op (.pair 1 2 1)) d f 1 := Exec.op _ _
  have h3 : f 3 = Data.list (((prefixBits k bs).map Data.bit).reverse) :=
    (hf.frame 3 (by decide)).trans ((hd.frame 3 (by decide)).trans (by simpa [bitmap] using hb3))
  have h1' : f 1 = bitmap (true :: bs.drop (k+1)) := by
    have hb2' := hb2.trans ((ha.frame 2 (by decide)).trans h2)
    change f 1 = Data.pair (Data.bit true) (bitmap (bs.drop (k+1)))
    simp [f,d,Op.apply,hb2',hb1,bitmap,Data.right_list,List.tail_drop]
  obtain ⟨out,ho,_,hout,_,_⟩ := restoreLoop_exec _ _ f h3 h1'
  refine ⟨out,?_,by simpa [set,bitmap] using hout⟩
  have hh := Exec.seq ha (Exec.seq hb (Exec.seq hd (Exec.seq hf ho)))
  convert hh using 1
  simp only [List.length_reverse,List.length_map,prefix_length]; omega

end OptimalSorting.SparseMark
