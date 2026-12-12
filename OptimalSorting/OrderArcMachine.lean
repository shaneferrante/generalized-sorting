import OptimalSorting.SplitMachine
import OptimalSorting.CoarseArray
import GeneralizedSorting.MachineRankComparison

/-! Construct the directed incidence list by comparing positions in the publicly
computed coarse order. Edges are read in their input order. -/
namespace OptimalSorting.OrderArcMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine
variable {n : ℕ} {G : Graph n}

theorem perm_length (xs : List (Vertex n)) (hu : xs.toFinset = univ) (hd : xs.Nodup) :
    xs.length = n := by rw [← List.toFinset_card_of_nodup hd,hu]; simp

def indexPerm (xs : List (Vertex n)) (hu : xs.toFinset = univ) (hd : xs.Nodup) : Equiv.Perm (Fin n) where
  toFun u := ⟨xs.idxOf u,(List.idxOf_lt_length_iff.mpr
    (List.mem_toFinset.mp (hu ▸ mem_univ u))).trans_eq (perm_length xs hu hd)⟩
  invFun i := xs[i.val]'(i.isLt.trans_eq (perm_length xs hu hd).symm)
  left_inv _ := List.getElem_idxOf ..
  right_inv i := Fin.ext (List.idxOf_getElem hd i.val _)

theorem rank_table (xs : List (Vertex n)) (hu : xs.toFinset = univ) (hd : xs.Nodup)
    (s : Store 8) (h0 : s 0 = Data.list (xs.map fun v => Data.unary v.val)) (h7 : s 7 = Data.unary n) :
    ∃ t c, Exec rankTableCode s t c ∧ c ≤ 14*n*n+20*n+9 ∧
      t 1 = Data.list (rankValues (indexPerm xs hu hd)) := by
  obtain ⟨t,c,ht,hc,ho⟩ := rankTableCode_exec xs s h0 h7
  rw [perm_length xs hu hd] at hc
  refine ⟨t,c,ht,by nlinarith,ho.trans (congrArg Data.list ?_)⟩
  apply List.ext_getElem
  · simp [fillRanks_length,rankValues]
  · intro i hi hj
    have hi' : i<n := by simpa [fillRanks_length] using hi
    let v : Fin n := ⟨i,hi'⟩
    have hh := fillRanks_position xs 0 (List.replicate n Data.nil) (by simp) hd v
      (List.mem_toFinset.mp (hu ▸ mem_univ v))
    simpa [List.getElem?_eq_getElem hi,rankValues,indexPerm,v] using hh

def low : Fin 8 → Fin 19 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide

def readEndpoints : List (Op 19) := [.left 9 8,.right 8 8,.left 5 9,.right 6 9]

def orientOne : Code 19 := .seq (opsCode readEndpoints) (.seq (rankBeforeCode.rename low)
  (.seq (.branch 2 (.op (.pair 9 6 5)) .skip) (.op (.pair 14 9 14))))

def arc (rank : Equiv.Perm (Fin n)) (e : Edge G) := oriented e.val (decide (rank e.val.1 < rank e.val.2))

def edgeData (e : Edge G) := SplitMachine.arcData e.val

theorem orient_one (rank : Equiv.Perm (Fin n)) (e : Edge G) (es : List (Edge G)) (acc : List Data)
    (s : Store 19) (h8 : s 8 = Data.list ((e::es).map edgeData)) (h14 : s 14 = Data.list acc)
    (h4 : s 4 = Data.list (rankValues rank)) :
    ∃ t c, Exec orientOne s t c ∧ c ≤ 13*n+43 ∧ t 8 = Data.list (es.map edgeData) ∧
      t 14 = Data.list (SplitMachine.arcData (arc rank e) :: acc) := by
  let a := opsRun readEndpoints s
  have ha : Exec (opsCode readEndpoints) s a 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,ho⟩ := rankBeforeCode_exec rank e.val.1 e.val.2 (a ∘ low)
    (by simpa [low,Function.comp_apply] using (ha.frame 4 (by decide)).trans h4)
    (by simp [low,Function.comp_apply,a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.left,edgeData,SplitMachine.arcData])
    (by simp [low,Function.comp_apply,a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.left,Data.right,edgeData,SplitMachine.arcData])
  obtain ⟨b,hb,hr⟩ := hu.rename _ low_inj a rfl
  have h2 : b 2 = Data.bit (decide (rank e.val.1 < rank e.val.2)) := (congrFun hr 2).trans ho
  have h8' : b 8 = Data.list (es.map edgeData) := (hb.frame 8 (by decide)).trans (by
    simp [a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.right])
  have h9' : b 9 = edgeData e := (hb.frame 9 (by decide)).trans (by
    simp [a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.left])
  have h5' : b 5 = Data.unary e.val.1.val := (hb.frame 5 (by decide)).trans (by
    simp [a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.left,edgeData,SplitMachine.arcData])
  have h6' : b 6 = Data.unary e.val.2.val := (hb.frame 6 (by decide)).trans (by
    simp [a,readEndpoints,opsRun,Op.apply,h8,Data.list,Data.left,Data.right,edgeData,SplitMachine.arcData])
  have h14' := (hb.frame 14 (by decide)).trans ((ha.frame 14 (by decide)).trans h14)
  obtain ⟨d,hd,h9⟩ : ∃ d, Exec (.branch 2 (.op (.pair 9 6 5)) .skip) b d 2 ∧
      d 9 = SplitMachine.arcData (arc rank e) := by
    by_cases h : rank e.val.1 < rank e.val.2
    · exact ⟨b,Exec.branch_pair (by simpa [h,Data.bit] using h2) (Exec.skip b),by simpa [arc,h,oriented,edgeData] using h9'⟩
    · exact ⟨_,Exec.branch_nil (by simpa [h,Data.bit] using h2) (Exec.op (.pair 9 6 5) b),
        by simp [Op.apply,arc,h,oriented,h5',h6',SplitMachine.arcData]⟩
  let out := (Op.pair (14 : Fin 19) 9 14).apply d
  have he : Exec (.op (.pair 14 9 14)) d out 1 := Exec.op _ _
  have hd14 := (hd.frame 14 (by decide)).trans h14'
  exact ⟨out,_,Exec.seq ha (Exec.seq hb (Exec.seq hd he)),by omega,(he.frame 8 (by decide)).trans
    ((hd.frame 8 (by decide)).trans h8'),by simp [out,Op.apply,h9,hd14,Data.list]⟩

theorem orient_loop (rank : Equiv.Perm (Fin n)) (es : List (Edge G)) (acc : List Data)
    (s : Store 19) (h8 : s 8 = Data.list (es.map edgeData)) (h14 : s 14 = Data.list acc)
    (h4 : s 4 = Data.list (rankValues rank)) :
    ∃ t c, Exec (.loop 8 orientOne) s t c ∧ c ≤ es.length*(13*n+44)+1 ∧
      t 14 = Data.list ((es.map (fun e => SplitMachine.arcData (arc rank e))).reverse ++ acc) := by
  induction es generalizing acc s with
  | nil => exact ⟨s,1,Exec.loop_nil h8,by simp,by simpa using h14⟩
  | cons e es ih =>
    obtain ⟨b,c,hb,hc,h8',h14'⟩ := orient_one rank e es acc s h8 h14 h4
    obtain ⟨t,k,ht,hk,ho⟩ := ih _ b h8' h14' ((hb.frame 4 (by decide)).trans h4)
    exact ⟨t,_,Exec.loop_pair (by simpa [Data.list] using h8) hb ht,by rw [List.length_cons,Nat.succ_mul]; omega,
      by simpa using ho⟩

def code : Code 19 := .seq (rankTableCode.rename low) (.seq (opsCode [.copy 4 1,.clear 14,.clear 15])
  (.seq (.loop 8 orientOne) (.seq (restoreLoop.rename SplitMachine.reverseRegs) (.op (.copy 17 15)))))

def budget (n m : ℕ) := 14*n*n+20*n+9 + m*(13*n+50)+15

theorem code_exec (xs : List (Vertex n)) (hu : xs.toFinset = univ) (hd : xs.Nodup)
    (es : List (Edge G)) (s : Store 19) (h0 : s 0 = Data.list (xs.map fun v => Data.unary v.val))
    (h7 : s 7 = Data.unary n) (h8 : s 8 = Data.list (es.map edgeData)) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n es.length ∧ t 17 =
      Data.list (es.map fun e => SplitMachine.arcData (oriented e.val (orderPredict xs e))) := by
  obtain ⟨u,c,hu',hc,hu1⟩ := rank_table xs hu hd (s ∘ low) h0 h7
  obtain ⟨a,ha,hr⟩ := hu'.rename _ low_inj s rfl
  have ha1 : a 1 = Data.list (rankValues (indexPerm xs hu hd)) := (congrFun hr 1).trans hu1
  let ops : List (Op 19) := [.copy 4 1,.clear 14,.clear 15]
  let b := opsRun ops a
  have hb : Exec (opsCode ops) a b 7 := opsCode_exec ..
  obtain ⟨d,k,hloop,hk,h14⟩ := orient_loop (indexPerm xs hu hd) es [] b
    ((hb.frame 8 (by decide)).trans ((ha.frame 8 (by decide)).trans h8)) rfl
    (by simp [b,ops,opsRun,Op.apply,ha1])
  let data := es.map fun e => SplitMachine.arcData (arc (indexPerm xs hu hd) e)
  obtain ⟨z,hz,_,hoz,_,_⟩ := restoreLoop_exec data.reverse [] (d ∘ SplitMachine.reverseRegs)
    (by simpa [SplitMachine.reverseRegs,data] using h14)
    (by simpa [SplitMachine.reverseRegs,b,ops,opsRun,Op.apply,Data.list] using hloop.frame 15 (by decide))
  obtain ⟨f,hf,hrep⟩ := hz.rename _ SplitMachine.reverse_inj d rfl
  have hf15 : f 15 = Data.list data := by simpa using (congrFun hrep 1).trans hoz
  let out := (Op.copy (17 : Fin 19) 15).apply f
  have he : Exec (.op (.copy 17 15)) f out 1 := Exec.op _ _
  refine ⟨out,_,Exec.seq ha (Exec.seq hb (Exec.seq hloop (Exec.seq hf he))),?_,?_⟩
  · simp only [List.length_reverse,data,List.length_map]; unfold budget
    rw [show 13*n+50=13*n+44+6 by omega,Nat.mul_add]; omega
  · exact (show out 17 = f 15 by simp [out,Op.apply]).trans hf15

end OptimalSorting.OrderArcMachine
