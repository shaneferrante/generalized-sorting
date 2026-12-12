import OptimalSorting.PhysicalSetMachine
import OptimalSorting.DenseNodeState
import OptimalSorting.LoopSegment

/-! The two children share a fixed loop. A visit instruction carries the
remaining density scales, and a join instruction remembers the parent set and
its held edges. -/
namespace OptimalSorting.VisitStackMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open DenseNodeMachine (edges)
open EdgeMatrixMachine (matrix)
variable {n : ℕ} {G : Graph n}

def low {r : ℕ} (h : r≤88) : Fin r → Fin 88 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤88) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 88 => j.val) e)

def levels : ℕ → Data
  | 0 => .nil
  | k+1 => .pair (Data.unary (Dense.Q (k+1))) (levels k)
def visit (k : ℕ) := Data.pair .nil (levels k)
def join (F J : Finset (Edge G)) := Data.pair (Data.bit true) (.pair (edges F) (edges J))

structure Public (S : Finset (Arc n)) (cut M : ℕ) (s : Store 88) : Prop where
  vertices : s 76=Data.unary n
  direction : s 78=matrix S
  cutoff : s 80=Data.unary cut
  root : s 81=Data.unary M

def pop : List (Op 88) := [.left 83 82,.right 82 82,.left 84 83,.right 83 83]
def pack : List (Op 88) := [.copy 64 76,.left 66 83,.copy 67 81,.copy 72 79,.copy 73 77,.copy 74 78,.copy 75 80]
def push : List (Op 88) := [.copy 64 76,.copy 65 0,.copy 66 77,.pair 85 77 0,.clear 86,.pair 87 86 86,
  .pair 85 87 85,.pair 82 85 82,.right 83 83,.pair 85 86 83,.pair 82 85 82,.pair 82 85 82]
def joinOps : List (Op 88) := [.copy 64 76,.left 66 83,.right 65 83,.copy 67 77]
def save : List (Op 88) := [.copy 77 22,.clear 2,.pair 2 2 2]
def leaf : List (Op 88) := [.clear 77,.clear 2,.pair 2 2 2]

def subtract : Code 88 := .seq (opsCode push) (.seq ((PhysicalSetMachine.code false).rename (low (by decide))) (opsCode save))
def unite : Code 88 := .seq (opsCode joinOps) (.seq (PhysicalSetMachine.unite.rename (low (by decide))) (opsCode save))
def after : Code 88 := .seq (.op (.copy 79 1)) (.branch 2 (.op (.clear 82)) subtract)
def active : Block 88 := .seq (.base (.pure (opsCode pack))) (.seq (DenseNodeMachine.code.rename (low (by decide))) (.base (.pure after)))
def body : Block 88 := .seq (.base (.pure (opsCode pop))) (.branch 84 (.branch 83 (.base (.pure (opsCode leaf))) active) (.base (.pure unite)))
def code : Block 88 := .loop 82 body

theorem prepare_node (F : Finset (Edge G)) (S : Finset (Arc n)) (cut M cap k : ℕ) (s : Store 88)
    (pub : Public S cut M s) (hf : s 77=edges F) (hc : s 79=Data.unary cap) (hl : s 83=levels (k+1)) :
    DenseNodeMachine.Inputs F S cut (Dense.Q (k+1)) M cap ((opsRun pack s) ∘ low (by decide)) := by
  refine ⟨pub.vertices,?_,pub.root,hc,hf,pub.direction,pub.cutoff⟩
  change (s 83).left=_
  rw [hl]; rfl

set_option maxRecDepth 15000 in
theorem subtract_exec (F J : Finset (Edge G)) (k : ℕ) (rest : Data) (s : Store 88) (hn : s 76=Data.unary n)
    (hF : s 77=edges F) (hJ : s 0=edges J) (hl : s 83=levels (k+1)) (hs : s 82=rest) :
    ∃ t c, Exec subtract s t c ∧ c≤PhysicalSetMachine.budget n F.card J.card+34 ∧
      t 77=edges (F \ J) ∧ t 82=.pair (visit k) (.pair (visit k) (.pair (join F J) rest)) ∧ t 2=Data.bit true := by
  let d := opsRun push s
  have hd : Exec (opsCode push) s d 25 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22⟩ := PhysicalSetMachine.code_exec false F J (d ∘ low (r:=76) (by decide))
    (by exact hn) (by exact hJ) (by exact hF)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun save b
  have ht : Exec (opsCode save) b t 7 := opsCode_exec ..
  refine ⟨t,_,Exec.seq hd (Exec.seq hb ht),by omega,(congrFun r 22).trans u22,?_,rfl⟩
  apply (hb.frame 82 (GeneralizedSorting.Machine.castLE_not_mem_writes (by decide) _ _ (by decide))).trans
  simp [d,push,opsRun,Op.apply,hl,hs,hF,hJ,visit,join,levels,Data.right,Data.bit]

set_option maxRecDepth 15000 in
theorem unite_exec (F J B : Finset (Edge G)) (s : Store 88) (hn : s 76=Data.unary n)
    (hB : s 77=edges B) (hs : s 83=.pair (edges F) (edges J)) :
    ∃ t c, Exec unite s t c ∧ c≤PhysicalSetMachine.unionBudget n F.card J.card B.card+18 ∧
      t 77=edges (F∩(J∪B)) ∧ t 2=Data.bit true := by
  let d := opsRun joinOps s
  have hd : Exec (opsCode joinOps) s d 9 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u22⟩ := PhysicalSetMachine.unite_exec F J B (d ∘ low (r:=76) (by decide)) (by exact hn)
    (by change (s 83).right=_; rw [hs]; rfl) (by change (s 83).left=_; rw [hs]; rfl) (by exact hB)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
  let t := opsRun save b
  have ht : Exec (opsCode save) b t 7 := opsCode_exec ..
  exact ⟨t,_,Exec.seq hd (Exec.seq hb ht),by omega,(congrFun r 22).trans u22,rfl⟩

theorem set_costs : ∃ P : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (F J B : Finset (Edge G)),
    PhysicalSetMachine.budget n F.card J.card+100 ≤ P.eval n ∧ PhysicalSetMachine.unionBudget n F.card J.card B.card+100 ≤ P.eval n := by
  open Polynomial in
    refine ⟨4*X+15+X^2*(32*X+58)+X^2*(8*X+41)+12+X^2*(32*X+58)+104,?_⟩
    intro n G F J B
    have hF := Partial.edge_count F
    have hJ := Partial.edge_count J
    have hB := Partial.edge_count B
    simp only [PhysicalSetMachine.unionBudget,PhysicalSetMachine.budget,PredictionMergeMachine.buildBudget,
      eval_add,eval_mul,eval_X,eval_pow,eval_ofNat]
    constructor
    · have h₁ := Nat.mul_le_mul_right (32*n+58) hJ
      have h₂ := Nat.mul_le_mul_right (8*n+41) hF
      omega
    · have h₁ := Nat.mul_le_mul_right (32*n+58) hJ
      have h₂ := Nat.mul_le_mul_right (8*n+41) hF
      have h₃ := Nat.mul_le_mul_right (32*n+58) hB
      omega

end OptimalSorting.VisitStackMachine
