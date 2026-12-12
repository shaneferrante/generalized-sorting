import OptimalSorting.TallyMachine
import GeneralizedSorting.MachinePredictionParameters

namespace OptimalSorting.ThresholdMachine
open GeneralizedSorting.Machine

theorem constant_frame {r : ℕ} (dst zero j : Fin r) (N : ℕ) (hd : j ≠ dst) (hz : j ≠ zero) :
    j ∉ (unaryConstantCode dst zero N).writes := by
  have hp : j ∉ (unaryPushCode dst zero N).writes := by
    induction N with
    | zero => simp [unaryPushCode,Code.writes]
    | succ N ih => simp [unaryPushCode,Code.writes,Op.destination,hd,ih]
  simp [unaryConstantCode,Code.writes,Op.destination,hz,hd,hp]

def scaled (a b : Fin 26) (factor : ℕ) : Code 26 :=
  .seq (product26Code a b) (.seq (unaryConstantCode 23 24 factor) (product26Code 2 23))

def scaledCost (x y A : ℕ) := y*(4*x+8)+A*(4*(x*y)+8)+2*A+25

theorem scaled_exec (a b : Fin 26) (hb : b≠0) (x y A : ℕ) (s : Store 26)
    (hx : s a = Data.unary x) (hy : s b = Data.unary y) :
    ∃ t, Exec (scaled a b A) s t (scaledCost x y A) ∧ t 2 = Data.unary (A*x*y) := by
  obtain ⟨f,hf,h2⟩ := product26Code_exec a b hb x y s hx hy
  obtain ⟨g,hg,h23⟩ := unaryConstantCode_exec (23 : Fin 26) 24 (by decide) A f
  obtain ⟨t,ht,ho⟩ := product26Code_exec 2 23 (by decide) (x*y) A g
    ((hg.frame 2 (constant_frame _ _ _ _ (by decide) (by decide))).trans h2) h23
  refine ⟨t,?_,ho.trans (congrArg Data.unary (by ring))⟩
  have hh := Exec.seq hf (Exec.seq hg ht)
  convert hh using 1; unfold scaledCost; omega

theorem scaled_frame (a b j : Fin 26) (A : ℕ) (hprod : j ∉ (product26Code a b).writes)
    (hprod' : j ∉ (product26Code 2 23).writes) (h23 : j≠23) (h24 : j≠24) : j ∉ (scaled a b A).writes := by
  simp [scaled,Code.writes,hprod,hprod',constant_frame _ _ _ _ h23 h24]

def compare : Code 26 := .seq (opsCode [.copy 0 2,.copy 1 21]) (.seq (compareCode.rename (TallyMachine.low (by decide)))
  (.branch 2 (.op (.pair 2 3 3)) (.op (.clear 2))))

theorem compare_exec (lhs rhs : ℕ) (s : Store 26) (h21 : s 21 = Data.unary lhs) (h2 : s 2 = Data.unary rhs) :
    ∃ t c, Exec compare s t c ∧ c ≤ 5*rhs+15 ∧ t 2 = Data.bit (decide (lhs ≤ rhs)) := by
  let ops : List (Op 26) := [.copy 0 2,.copy 1 21]
  let a := opsRun ops s
  have ha : Exec (opsCode ops) s a 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,hu2,hu3⟩ := compareCode_exec rhs lhs (a ∘ TallyMachine.low (by decide))
    (by simp [a,ops,opsRun,Op.apply,h2,TallyMachine.low,Function.comp_apply])
    (by simp [a,ops,opsRun,Op.apply,h21,TallyMachine.low,Function.comp_apply])
  obtain ⟨b,hb,hr⟩ := hu.rename _ (TallyMachine.low_inj _) a rfl
  have hb2 : b 2 = Data.bit (decide (rhs<lhs)) := (congrFun hr 2).trans hu2
  have hb3 : b 3 = .nil := (congrFun hr 3).trans hu3
  obtain ⟨f,hf,ho⟩ : ∃ f, Exec (.branch 2 (.op (.pair 2 3 3)) (.op (.clear 2))) b f 2 ∧
      f 2 = Data.bit (decide (lhs≤rhs)) := by
    by_cases he : rhs<lhs
    · exact ⟨_,Exec.branch_pair (by simpa [he,Data.bit] using hb2) (Exec.op _ b),by simp [Op.apply,he.not_ge,Data.bit]⟩
    · exact ⟨_,Exec.branch_nil (by simpa [he,Data.bit] using hb2) (Exec.op _ b),by simp [Op.apply,Nat.le_of_not_gt he,hb3,Data.bit]⟩
  exact ⟨f,_,Exec.seq ha (Exec.seq hb hf),by omega,ho⟩

def test (A B : ℕ) : Code 26 := .seq (scaled 18 20 A) (.seq (.op (.copy 21 2)) (.seq (scaled 19 16 B) compare))

def testCost (t D k bad A B : ℕ) := scaledCost t k A + scaledCost D bad B + 5*(B*D*bad)+19

theorem test_exec (A B t D k bad : ℕ) (s : Store 26) (h18 : s 18 = Data.unary t) (h19 : s 19 = Data.unary D)
    (h20 : s 20 = Data.unary k) (h16 : s 16 = Data.unary bad) :
    ∃ out c, Exec (test A B) s out c ∧ c ≤ testCost t D k bad A B ∧
      out 2 = Data.bit (decide (A*t*k ≤ B*D*bad)) := by
  obtain ⟨f,hf,hf2⟩ := scaled_exec 18 20 (by decide) t k A s h18 h20
  let g := (Op.copy (21 : Fin 26) 2).apply f
  have hg : Exec (.op (.copy 21 2)) f g 1 := Exec.op _ _
  obtain ⟨b,hb,hb2⟩ := scaled_exec 19 16 (by decide) D bad B g
    ((hg.frame 19 (by decide)).trans ((hf.frame 19 (scaled_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide))).trans h19))
    ((hg.frame 16 (by decide)).trans ((hf.frame 16 (scaled_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide))).trans h16))
  obtain ⟨out,c,ho,hc,h2⟩ := compare_exec _ _ b
    ((hb.frame 21 (scaled_frame _ _ _ _ (by decide) (by decide) (by decide) (by decide))).trans (by simpa [g,Op.apply] using hf2)) hb2
  exact ⟨out,_,Exec.seq hf (Exec.seq hg (Exec.seq hb ho)),by unfold testCost; omega,h2⟩

end OptimalSorting.ThresholdMachine
