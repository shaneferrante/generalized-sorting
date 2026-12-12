import OptimalSorting.CoarseCountMachine
import OptimalSorting.WidthMachine
import GeneralizedSorting.MachineClog

namespace OptimalSorting.StageArithmetic
open GeneralizedSorting GeneralizedSorting.Machine

/-- Operations needed for the integer schedules in Section 6. Operands are
unary words in registers 0 and 1. Every operation returns its value in 4. -/
inductive Operator where
  | literal (k : ℕ) | pred | add | mul | div | ceilDiv | clog | powTwo

def Operator.value : Operator → ℕ → ℕ → ℕ
  | .literal k, _, _ => k
  | .pred, x, _ => x-1
  | .add, x, y => x+y
  | .mul, x, y => x*y
  | .div, x, y => x/y
  | .ceilDiv, x, y => x ⌈/⌉ y
  | .clog, x, _ => Nat.clog 2 x
  | .powTwo, x, _ => 2^x

def low {r : ℕ} (h : r≤30) : Fin r → Fin 30 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤30) : Function.Injective (low h) :=
  fun _ _ eq => Fin.ext (congrArg (fun z : Fin 30 => z.val) eq)

def Operator.code : Operator → Code 30
  | .literal k => unaryConstantCode 4 2 k
  | .pred => .op (.right 4 0)
  | .add => .seq (addCode.rename (low (by decide))) (.op (.copy 4 1))
  | .mul => .seq (.op (.clear 2)) (.seq (multiplyAddCode.rename (low (by decide))) (.op (.copy 4 2)))
  | .div => divisionCode.rename (low (by decide))
  | .ceilDiv => .seq (opsCode [.copy 8 0,.copy 7 1]) (.seq (WidthMachine.code.rename (low (by decide))) (.op (.copy 4 11)))
  | .clog => .seq (.op (.copy 7 0)) (clogCode.rename (low (by decide)))
  | .powTwo => .seq (opsCode [.copy 4 0,.clear 2,.pair 29 2 2]) (.seq (.loop 4 CoarseCountMachine.doubleCode) (.op (.copy 4 29)))

def bound (x y z : ℕ) := 2*z + 4*x + y*(4*x+8) + 13*x + (4*x+13*(x+y)) + 14*x^2+19*x + x*(4*z+16) + 100

theorem Operator.exec (op : Operator) (x y : ℕ) (s : Store 30) (h0 : s 0 = Data.unary x) (h1 : s 1 = Data.unary y) :
    ∃ t c, Exec op.code s t c ∧ c≤bound x y (op.value x y) ∧ t 4 = Data.unary (op.value x y) := by
  cases op with
  | literal k =>
    obtain ⟨t,ht,h4⟩ := unaryConstantCode_exec (4:Fin 30) 2 (by decide) k s
    exact ⟨t,_,ht,by simp only [bound,Operator.value]; omega,h4⟩
  | pred =>
    refine ⟨_,_,Exec.op (.right 4 0) s,by unfold bound; omega,?_⟩
    cases x <;> simp [Op.apply,h0,Operator.value,Data.unary,Data.right]
  | add =>
    obtain ⟨u,hu,_,hu1⟩ := addCode_exec x y (s ∘ low (by decide)) h0 h1
    obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) s rfl
    exact ⟨_,_,Exec.seq ht (Exec.op (.copy 4 1) t),by unfold bound; omega,
      (congrFun r 1).trans (hu1.trans (congrArg Data.unary (Nat.add_comm ..)))⟩
  | mul =>
    let d := (Op.clear (2:Fin 30)).apply s
    have hd : Exec (.op (.clear 2)) s d 1 := .op _ _
    obtain ⟨u,hu,hu2,_,_⟩ := multiplyAddCode_exec x y 0 (d ∘ low (by decide)) h0 h1 rfl
    obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
    exact ⟨_,_,Exec.seq hd (Exec.seq ht (Exec.op (.copy 4 2) t)),by unfold bound; omega,
      (congrFun r 2).trans (by simpa using hu2)⟩
  | div =>
    obtain ⟨u,c,hu,hc,hu4,_,_⟩ := divisionCode_exec x y (s ∘ low (by decide)) h0 h1
    obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) s rfl
    exact ⟨t,c,ht,by unfold bound; omega,(congrFun r 4).trans hu4⟩
  | ceilDiv =>
    let d := opsRun [.copy (8:Fin 30) 0,.copy 7 1] s
    have hd : Exec (opsCode [.copy 8 0,.copy 7 1]) s d 5 := opsCode_exec ..
    obtain ⟨u,c,hu,hc,hu11⟩ := WidthMachine.code_exec (List.replicate x Data.nil) y (d ∘ low (by decide))
      (by change s 0 = _; rw [h0,unary_list]) (by exact h1)
    obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
    simp only [List.length_replicate,WidthMachine.budget] at hc hu11
    exact ⟨_,_,Exec.seq hd (Exec.seq ht (Exec.op (.copy 4 11) t)),by unfold bound; omega,(congrFun r 11).trans hu11⟩
  | clog =>
    let d := (Op.copy (7:Fin 30) 0).apply s
    obtain ⟨u,c,hu,hc,_,hu4⟩ := clogCode_exec x (d ∘ low (by decide)) (by exact h0)
    obtain ⟨t,ht,r⟩ := hu.rename _ (low_inj _) d rfl
    exact ⟨t,_,Exec.seq (Exec.op (.copy 7 0) s) ht,by unfold bound; omega,(congrFun r 4).trans hu4⟩
  | powTwo =>
    let ops : List (Op 30) := [.copy 4 0,.clear 2,.pair 29 2 2]
    let d := opsRun ops s
    have hd : Exec (opsCode ops) s d 7 := opsCode_exec ..
    obtain ⟨t,c,ht,hc,h29⟩ := CoarseCountMachine.scale_loop x 1 d h0 rfl
    simp only [Nat.mul_one] at hc h29
    exact ⟨_,_,Exec.seq hd (Exec.seq ht (Exec.op (.copy 4 29) t)),by simp only [bound,Operator.value]; omega,h29⟩

end OptimalSorting.StageArithmetic
