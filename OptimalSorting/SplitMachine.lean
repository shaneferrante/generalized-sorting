import OptimalSorting.CopyTable

/-! Compute both degree-split tables from the predicted arcs, preserving the physical slot order. -/
namespace OptimalSorting.SplitMachine
open GeneralizedSorting GeneralizedSorting.Machine Model Incidences CopyTable

variable {n : ℕ} {G : Graph n}

def arcData (p : Arc n) := Data.pair (Data.unary p.1.val) (Data.unary p.2.val)

def endpoint (head : Bool) (p : Arc n) := if head then p.2.val else p.1.val

def projection (head : Bool) : Op 19 := if head then .right 1 1 else .left 1 1

def collect (head : Bool) : List (Op 19) :=
  [.left 1 0, projection head, .pair 14 1 14, .pair 13 15 13, .right 0 0]

theorem collect_loop (head : Bool) (xs : List (Arc n)) (acc : List Data) (k : ℕ) (s : Store 19)
    (h0 : s 0 = Data.list (xs.map arcData)) (h14 : s 14 = Data.list acc)
    (h13 : s 13 = Data.unary k) (h15 : s 15 = .nil) :
    ∃ t, Exec (.loop 0 (opsCode (collect head))) s t (12*xs.length+1) ∧
      t 14 = Data.list ((xs.map (fun p => Data.unary (endpoint head p))).reverse ++ acc) ∧
      t 13 = Data.unary (k+xs.length) ∧ t 15 = .nil := by
  induction xs generalizing s acc k with
  | nil => exact ⟨s, Exec.loop_nil h0, by simpa using h14, by simpa using h13, h15⟩
  | cons p xs ih =>
    let t := opsRun (collect head) s
    have he : Exec (opsCode (collect head)) s t 11 := opsCode_exec .. 
    have h0' : t 0 = Data.list (xs.map arcData) := by
      cases head <;> simp [t,collect,projection,opsRun,Op.apply,h0,Data.list,Data.right]
    have h14' : t 14 = Data.list (Data.unary (endpoint head p) :: acc) := by
      cases head <;> simp [t,collect,projection,endpoint,opsRun,Op.apply,h0,h14,Data.list,Data.left,Data.right,arcData]
    have h13' : t 13 = Data.unary (k+1) := by
      cases head <;> simp [t,collect,projection,opsRun,Op.apply,h13,h15,Data.unary]
    have h15' : t 15 = .nil := by cases head <;> exact (he.frame 15 (by decide)).trans h15
    obtain ⟨u,hu,hu14,hu13,hu15⟩ := ih _ _ t h0' h14' h13' h15'
    refine ⟨u,?_,by simpa using hu14,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu13,hu15⟩
    have h := Exec.loop_pair (r := (0 : Fin 19)) (by simpa [Data.list] using h0) he hu
    convert h using 1
    simp
    omega

def reverseRegs : Fin 5 → Fin 19 := ![0,15,1,14,16]
theorem reverse_inj : Function.Injective reverseRegs := by decide

def projectInit : List (Op 19) := [.copy 0 17,.clear 14,.clear 13,.clear 15]

def project (head : Bool) : Code 19 := .seq (opsCode projectInit) (.seq (.loop 0 (opsCode (collect head)))
  (.seq (restoreLoop.rename reverseRegs) (opsCode [.copy 8 15,.copy 16 13])))

theorem project_exec (head : Bool) (xs : List (Arc n)) (s : Store 19)
    (h17 : s 17 = Data.list (xs.map arcData)) :
    ∃ t, Exec (project head) s t (18*xs.length+19) ∧
      t 8 = Data.list (xs.map fun p => Data.unary (endpoint head p)) ∧ t 16 = Data.unary xs.length := by
  let a := opsRun projectInit s
  have ha : Exec (opsCode projectInit) s a 9 := opsCode_exec ..
  obtain ⟨b,hb,h14,h13,h15⟩ := collect_loop head xs [] 0 a
    (by simpa [a,projectInit,opsRun,Op.apply] using h17) (by rfl) (by rfl) (by rfl)
  obtain ⟨u,hu,_,ho,_,_⟩ := restoreLoop_exec (xs.map fun p => Data.unary (endpoint head p)).reverse []
    (b ∘ reverseRegs) (by simpa [reverseRegs] using h14) (by simpa [reverseRegs,Data.list] using h15)
  obtain ⟨d,hd,hr⟩ := hu.rename _ reverse_inj b rfl
  have hd15 : d 15 = Data.list (xs.map fun p => Data.unary (endpoint head p)) := by
    simpa using (congrFun hr 1).trans ho
  have hd13 := (hd.frame 13 (by decide)).trans h13
  let ops : List (Op 19) := [.copy 8 15,.copy 16 13]
  let t := opsRun ops d
  have ht : Exec (opsCode ops) d t 5 := opsCode_exec ..
  refine ⟨t,?_,by simpa [t,ops,opsRun,Op.apply] using hd15,by simpa [t,ops,opsRun,Op.apply] using hd13⟩
  have h := Exec.seq ha (Exec.seq hb (Exec.seq hd ht))
  convert h using 1
  simp
  omega

def lowRegs : Fin 17 → Fin 19 := Fin.castLE (by decide)
theorem low_inj : Function.Injective lowRegs := by decide

def sideCode (head : Bool) : Code 19 := .seq (project head) (CopyTable.code.rename lowRegs)

def sideBudget (n m : ℕ) := 18*m+20+CopyTable.budget n m

def arcs (a : Incidences.Array G) := Data.list ((a.edges.map a.arc).map arcData)
def table (a : Incidences.Array G) (head : Bool) :=
  Data.list ((List.range a.edges.length).map fun j => Data.unary (a.code head j))

theorem side_exec (a : Incidences.Array G) (head : Bool) (s : Store 19)
    (h17 : s 17 = arcs a) (h11 : s 11 = Data.unary a.width) :
    ∃ t c, Exec (sideCode head) s t c ∧ c ≤ sideBudget n a.edges.length ∧ t 15 = table a head := by
  obtain ⟨b,hb,h8,h16⟩ := project_exec head (a.edges.map a.arc) s h17
  have hx : ((a.edges.map a.arc).map fun p => Data.unary (endpoint head p)) =
      ((List.range a.edges.length).map (a.vertex head)).map Data.unary := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      have hi' : i<a.edges.length := by simpa using hi
      simp [a.vertex_at hi',endpoint]
  obtain ⟨u,c,hu,hc,ho⟩ := incidence_table a head (b ∘ lowRegs)
    (by simpa [lowRegs,labels,Function.comp_apply,← hx] using h8)
    (by cases head <;> exact (hb.frame 11 (by decide)).trans h11)
    (by simpa [lowRegs,Function.comp_apply] using h16)
  obtain ⟨t,ht,hr⟩ := hu.rename _ low_inj b rfl
  exact ⟨t,_,Exec.seq hb ht,by simp only [List.length_map]; unfold sideBudget; omega,(congrFun hr 15).trans ho⟩

def code : Code 19 := .seq (sideCode false) (.seq (.op (.copy 18 15)) (sideCode true))

def budget (n m : ℕ) := 2 * sideBudget n m + 3

set_option maxRecDepth 6000 in
theorem code_exec (a : Incidences.Array G) (s : Store 19)
    (h17 : s 17 = arcs a) (h11 : s 11 = Data.unary a.width) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n a.edges.length ∧ t 18 = table a false ∧ t 15 = table a true := by
  obtain ⟨b,c,hb,hc,ho⟩ := side_exec a false s h17 h11
  let d := (Op.copy (18 : Fin 19) 15).apply b
  have hd : Exec (.op (.copy 18 15)) b d 1 := Exec.op _ _
  obtain ⟨t,k,ht,hk,hh⟩ := side_exec a true d
    ((hd.frame 17 (by decide)).trans ((hb.frame 17 (by decide)).trans h17))
    ((hd.frame 11 (by decide)).trans ((hb.frame 11 (by decide)).trans h11))
  refine ⟨t,_,Exec.seq hb (Exec.seq hd ht),by unfold budget; omega,(ht.frame 18 (by decide)).trans ?_,hh⟩
  simpa [d,Op.apply] using ho

end OptimalSorting.SplitMachine
