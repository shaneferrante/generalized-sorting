import OptimalSorting.RecursiveVisitRAM
import OptimalSorting.PreparationRAM

namespace OptimalSorting.DenseBlockMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open OrdinaryRoundMachine (State decode)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤93) : Fin r → Fin 93 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤93) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 93 => j.val) e)

def save : List (Op 93) := [.copy 88 77,.copy 91 80]
def before : List (Op 93) := [.copy 92 77,.copy 64 76,.copy 65 77,.copy 66 88]
def setup : List (Op 93) := [.copy 77 22,.copy 80 91,.copy 81 90,.copy 82 89]
def enter : Code 93 := .seq (opsCode before) (.seq ((PhysicalSetMachine.code false).rename (low (by decide))) (opsCode setup))
def afterOps : List (Op 93) := [.copy 64 76,.copy 65 92,.copy 66 88,.copy 67 77]
def store : List (Op 93) := [.copy 77 22,.clear 2,.pair 2 2 2]
def finish : Code 93 := .seq (opsCode afterOps) (.seq (PhysicalSetMachine.unite.rename (low (by decide))) (opsCode store))
def commit : Block 93 := .seq (.base (.pure enter)) (.seq (VisitStackMachine.root.rename (low (by decide))) (.branch 2 (.base (.pure .skip)) (.base (.pure finish))))
def code : Block 93 := .seq (.base (.pure (opsCode save))) (.seq (PreparationMachine.code.rename (low (by decide))) (.branch 2 (.base (.pure .skip)) commit))

structure Inputs (F : Finset (Edge G)) (cut M k cap : ℕ) (s : Store 93) : Prop where
  vertices : s 76=Data.unary n
  edgesReg : s 77=edges F
  allowance : s 79=Data.unary cap
  cutoff : s 80=Data.unary cut
  rounds : s 81=Data.unary (Dense.B k)
  height : s 89=Data.unary k
  root : s 90=Data.unary M

structure Returned (v : Result (State G)) (s : Store 93) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  output : ∀ z, v.value=some z → s 77=edges z.1 ∧ s 78=EdgeMatrixMachine.matrix z.2

def combined (z : State G) (F : Finset (Edge G)) (Y : RecursiveProgram.Result (F \ z.1)) : State G := ((z.1∩F)∪Y.val,z.2)

set_option maxRecDepth 12000 in
theorem enter_exec (F : Finset (Edge G)) (z : State G) (cut M k : ℕ) (s : Store 93)
    (hn : s 76=Data.unary n) (hp : s 77=edges z.1) (hs : s 78=EdgeMatrixMachine.matrix z.2)
    (h88 : s 88=edges F) (h89 : s 89=Data.unary k) (h90 : s 90=Data.unary M) (h91 : s 91=Data.unary cut) :
    ∃ t c, Exec enter s t c ∧ c≤PhysicalSetMachine.budget n F.card z.1.card+20 ∧
      VisitStackMachine.Public z.2 cut M (t ∘ low (by decide)) ∧ t 77=edges (F \ z.1) ∧ t 82=Data.unary k ∧ t 92=edges z.1 := by
  let d := opsRun before s
  have hd : Exec (opsCode before) s d 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22⟩ := PhysicalSetMachine.code_exec false F z.1 (d ∘ low (r:=76) (by decide))
    (by exact hn) (by exact hp) (by exact h88)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun setup b
  have ht : Exec (opsCode setup) b t 9 := opsCode_exec ..
  have run := Exec.seq hd (Exec.seq hb ht)
  refine ⟨t,_,run,by omega,⟨(run.frame 76 (by decide)).trans hn,(run.frame 78 (by decide)).trans hs,
    (hb.frame 91 (by decide)).trans h91,(hb.frame 90 (by decide)).trans h90⟩,(congrFun r 22).trans u22,
    (hb.frame 89 (by decide)).trans h89,(hb.frame 92 (by decide)).trans hp⟩

set_option maxRecDepth 12000 in
theorem finish_exec (F : Finset (Edge G)) (z : State G) (Y : RecursiveProgram.Result (F \ z.1)) (s : Store 93)
    (hn : s 76=Data.unary n) (h88 : s 88=edges F) (h92 : s 92=edges z.1) (h77 : s 77=edges Y.val) :
    ∃ t c, Exec finish s t c ∧ c≤PhysicalSetMachine.unionBudget n F.card z.1.card Y.val.card+18 ∧
      t 77=edges (combined z F Y).1 ∧ t 78=s 78 ∧ t 2=Data.bit true ∧ t 79=s 79 := by
  let d := opsRun afterOps s
  have hd : Exec (opsCode afterOps) s d 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22⟩ := PhysicalSetMachine.unite_exec F z.1 Y.val (d ∘ low (r:=76) (by decide))
    (by exact hn) (by exact h92) (by exact h88) (by exact h77)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun store b
  have ht : Exec (opsCode store) b t 7 := opsCode_exec ..
  have run := Exec.seq hd (Exec.seq hb ht)
  have eq : F∩(z.1∪Y.val)=(combined z F Y).1 := by simp [combined,inter_union_distrib_left,inter_eq_right.mpr (Y.property.trans sdiff_subset),inter_comm]
  refine ⟨t,_,run,by omega,(congrFun r 22).trans (eq ▸ u22),run.frame 78 (by decide),rfl,run.frame 79 (by decide)⟩

theorem commit_law (F : Finset (Edge G)) (z : State G) (cut M k cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool)
    (v : Result (RecursiveProgram.Result (F \ z.1))) (hv : Traces (RecursiveProgram.visit (DenseBlock.node (decode z).direction cut M) k (F \ z.1))
      h bits cap i v) : Traces (DenseBlock.commit F cut M k (decode z)) h bits cap i ((v.map (combined z F)).map decode) := by
  have h₁ := @Traces.map _ _ _ _ _ _ _ _ _ _ hv Subtype.val
  let f := fun Y : Finset (Edge G) => (⟨(z.1∩F)∪Y,(decode z).direction⟩ : Partial.Prediction G)
  have h₂ := @Traces.map _ _ _ _ _ _ _ _ _ _ h₁ f
  change Traces _ h bits cap i _ at h₂
  have eq : (v.map Subtype.val).map f=(v.map (combined z F)).map decode := by
    cases hx : v.value <;> simp [Result.map,hx,f,combined,decode]
  rw [eq] at h₂
  exact @h₂

theorem above {r : ℕ} (j : Fin 93) (code : Block r) (hr : r≤93) (hj : r≤j.val) : j∉(code.rename (low hr)).writes := by
  rw [Block.rename_writes]; intro hm; obtain ⟨v,_,rfl⟩ := mem_image.mp hm
  exact Nat.not_le_of_gt v.isLt hj

end OptimalSorting.DenseBlockMachine
