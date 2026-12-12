import OptimalSorting.CopyMachine
import OptimalSorting.Incidences
import GeneralizedSorting.MachineTopological

/-! Building the degree-split identifier list in physical incidence order. -/
namespace OptimalSorting.CopyTable
open GeneralizedSorting GeneralizedSorting.Machine Finset DegreeSplit PositionMachine

def low : Fin 12 → Fin 17 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := by decide

def labels (v : ℕ → ℕ) (m : ℕ) := Data.list (((List.range m).map v).map Data.unary)

def entries (v : ℕ → ℕ) (D m i : ℕ) :=
  (List.range i).map fun j => Data.unary (copy (range m) v D j)

def step : Code 17 := .seq (.op (.copy 9 13)) (.seq (copyCode.rename low)
  (opsCode [.pair 14 2 14, .pair 13 15 13, .right 12 12]))

theorem step_exec (v : ℕ → ℕ) (D m N i k : ℕ) (hi : i<m) (hv : ∀ j<m, v j ≤ N)
    (s : Store 17) (hs8 : s 8 = labels v m) (hs11 : s 11 = Data.unary D)
    (hs12 : s 12 = Data.unary (k+1)) (hs13 : s 13 = Data.unary i)
    (hs14 : s 14 = Data.list (entries v D m i).reverse) (hs15 : s 15 = .nil) :
    ∃ t c, Exec step s t c ∧ c ≤ copyBudget N m + 10 ∧
      t 8 = labels v m ∧ t 11 = Data.unary D ∧ t 12 = Data.unary k ∧
      t 13 = Data.unary (i+1) ∧ t 14 = Data.list (entries v D m (i+1)).reverse ∧ t 15 = .nil := by
  let a := (Op.copy (9 : Fin 17) 13).apply s
  have ha : Exec (.op (.copy 9 13)) s a 1 := Exec.op _ _
  obtain ⟨u,c,hu,hc,hu2⟩ := copy_code v m i N D hi hv (a ∘ low)
    (by simpa [low,a,Op.apply,labels] using hs8)
    (by simpa [low,a,Op.apply] using hs13)
    (by simpa [low,a,Op.apply] using hs11)
  obtain ⟨b,hb,hrep⟩ := hu.rename low low_inj a rfl
  have h2 : b 2 = Data.unary (copy (range m) v D i) := (congrFun hrep 2).trans hu2
  have h12 := (hb.frame 12 (by decide)).trans ((ha.frame 12 (by decide)).trans hs12)
  have h13 := (hb.frame 13 (by decide)).trans ((ha.frame 13 (by decide)).trans hs13)
  have h14 := (hb.frame 14 (by decide)).trans ((ha.frame 14 (by decide)).trans hs14)
  have h15 := (hb.frame 15 (by decide)).trans ((ha.frame 15 (by decide)).trans hs15)
  let ops : List (Op 17) := [.pair 14 2 14, .pair 13 15 13, .right 12 12]
  let t := opsRun ops b
  have ht : Exec (opsCode ops) b t 7 := opsCode_exec .. 
  have he := Exec.seq ha (Exec.seq hb ht)
  refine ⟨t,_,he,by omega,(he.frame 8 (by decide)).trans hs8,(he.frame 11 (by decide)).trans hs11,
    ?_,?_,?_,(he.frame 15 (by decide)).trans hs15⟩
  · simp [t,ops,opsRun,Op.apply,h12,Data.unary,Data.right]
  · simp [t,ops,opsRun,Op.apply,h13,h15,Data.unary]
  · simp [t,ops,opsRun,Op.apply,h2,h14,entries,List.range_succ,Data.list]

def loop : Code 17 := .loop 12 step

theorem loop_exec (v : ℕ → ℕ) (D m N : ℕ) (hv : ∀ j<m, v j ≤ N) (k i : ℕ)
    (hki : i+k=m) (s : Store 17) (hs8 : s 8 = labels v m) (hs11 : s 11 = Data.unary D)
    (hs12 : s 12 = Data.unary k) (hs13 : s 13 = Data.unary i)
    (hs14 : s 14 = Data.list (entries v D m i).reverse) (hs15 : s 15 = .nil) :
    ∃ t c, Exec loop s t c ∧ c ≤ k*(copyBudget N m + 11)+1 ∧
      t 14 = Data.list (entries v D m m).reverse ∧ t 15 = .nil := by
  induction k generalizing i s with
  | zero =>
    simp only [Nat.add_zero] at hki
    exact ⟨s,1,Exec.loop_nil hs12,by simp,hki ▸ hs14,hs15⟩
  | succ k ih =>
    obtain ⟨a,c,ha,hc,h8,h11,h12,h13,h14,h15⟩ :=
      step_exec v D m N i k (by omega) hv s hs8 hs11 hs12 hs13 hs14 hs15
    obtain ⟨t,b,ht,hb,hr,hn⟩ := ih (i+1) (by omega) a h8 h11 h12 h13 h14 h15
    exact ⟨t,_,Exec.loop_pair hs12 ha ht,by rw [Nat.succ_mul]; omega,hr,hn⟩

def init : List (Op 17) := [.copy 12 16,.clear 13,.clear 14,.clear 15]

def code : Code 17 := .seq (opsCode init) (.seq loop (restoreLoop.rename topoReverseRegisters))

def budget (N m : ℕ) := m*(copyBudget N m+17)+13

theorem code_exec (v : ℕ → ℕ) (D m N : ℕ) (hv : ∀ j<m, v j ≤ N)
    (s : Store 17) (hs8 : s 8 = labels v m) (hs11 : s 11 = Data.unary D)
    (hs16 : s 16 = Data.unary m) :
    ∃ t c, Exec code s t c ∧ c ≤ budget N m ∧ t 15 = Data.list (entries v D m m) := by
  let a := opsRun init s
  have ha : Exec (opsCode init) s a 9 := opsCode_exec ..
  obtain ⟨b,c,hb,hc,h14,h15⟩ := loop_exec v D m N hv m 0 (by omega) a
    ((ha.frame 8 (by decide)).trans hs8) ((ha.frame 11 (by decide)).trans hs11)
    (by simpa [a,init,opsRun,Op.apply] using hs16)
    (by simp [a,init,opsRun,Op.apply,Data.unary])
    (by simp [a,init,opsRun,Op.apply,entries,Data.list])
    (by simp [a,init,opsRun,Op.apply])
  obtain ⟨u,hu,_,ho,_,_⟩ := restoreLoop_exec (entries v D m m).reverse [] (b ∘ topoReverseRegisters)
    (by simpa [topoReverseRegisters] using h14) (by simpa [topoReverseRegisters,Data.list] using h15)
  obtain ⟨t,ht,hr⟩ := hu.rename _ topoReverseRegisters_injective b rfl
  refine ⟨t,_,Exec.seq ha (Exec.seq hb ht),?_,by simpa using (congrFun hr 1).trans ho⟩
  simp only [List.length_reverse,entries,List.length_map,List.length_range]
  unfold budget
  rw [show copyBudget N m+17=copyBudget N m+11+6 by omega,Nat.mul_add]
  omega

open Model Incidences
variable {n : ℕ} {G : Graph n}

theorem incidence_table (a : Incidences.Array G) (head : Bool) (s : Store 17)
    (hs8 : s 8 = labels (a.vertex head) a.edges.length) (hs11 : s 11 = Data.unary a.width)
    (hs16 : s 16 = Data.unary a.edges.length) :
    ∃ t c, Exec code s t c ∧ c ≤ budget n a.edges.length ∧ t 15 =
      Data.list ((List.range a.edges.length).map fun j => Data.unary (a.code head j)) := by
  apply code_exec (a.vertex head) a.width a.edges.length n _ s hs8 hs11 hs16
  intro j hj
  rw [a.vertex_at hj]
  split <;> exact (Fin.isLt _).le

end OptimalSorting.CopyTable
