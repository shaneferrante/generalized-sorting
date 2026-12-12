import OptimalSorting.CopyPosition
import GeneralizedSorting.MachineEquality
import GeneralizedSorting.MachineLookup
import GeneralizedSorting.MachineStraightLine

namespace OptimalSorting.PositionMachine
open GeneralizedSorting.Machine

def regs {k : ℕ} (hk : k ≤ 12) : Fin k → Fin 12 := Fin.castLE hk

theorem regs_inj {k : ℕ} (hk : k ≤ 12) : Function.Injective (regs hk) := fun _ _ h => Fin.ext (congrArg (fun z : Fin 12 => z.val) h)

def headCode : Code 12 := opsCode [.left 0 6,.copy 1 10,.right 6 6,.right 7 7]
def addIfEqual : Code 12 := .branch 2 .skip (.op (.pair 5 4 5))
def countBody : Code 12 := .seq headCode (.seq (equalityCode.rename (regs (by decide))) addIfEqual)
def countLoop : Code 12 := .loop 7 countBody

theorem count_iteration (x u k a : ℕ) (xs : List ℕ) (s : Store 12)
    (h6 : s 6 = Data.list ((x::xs).map Data.unary)) (h7 : s 7 = Data.unary (k+1))
    (h10 : s 10 = Data.unary u) (h5 : s 5 = Data.unary a) (h4 : s 4 = .nil) :
    ∃ out c, Exec countBody s out c ∧ c ≤ 7*x+23 ∧ out 5 = Data.unary (if x=u then a+1 else a) ∧
      out 6 = Data.list (xs.map Data.unary) ∧ out 7 = Data.unary k := by
  let ops : List (Op 12) := [.left 0 6,.copy 1 10,.right 6 6,.right 7 7]
  let t := opsRun ops s
  have he : Exec headCode s t 9 := opsCode_exec ops s
  obtain ⟨small,c,hh,hc,h2⟩ := equalityCode_exec x u (t ∘ regs (by decide))
    (by simp [t,ops,opsRun,Op.apply,h6,regs,Function.comp_apply,Data.list,Data.left])
    (by simp [t,ops,opsRun,Op.apply,h10,regs,Function.comp_apply])
  obtain ⟨b,hb,hv⟩ := hh.rename _ (regs_inj _) t rfl
  have hb2 : b 2 = Data.bit (decide (x=u)) := (congrFun hv 2).trans h2
  have hb4 : b 4 = .nil := (hb.frame 4 (by decide)).trans (he.frame 4 (by decide) |>.trans h4)
  have hb5 : b 5 = Data.unary a := (hb.frame 5 (by decide)).trans ((he.frame 5 (by decide)).trans h5)
  have hb6 : b 6 = Data.list (xs.map Data.unary) := (hb.frame 6 (by decide)).trans (by
    simp [t,ops,opsRun,Op.apply,h6,Data.list,Data.right])
  have hb7 : b 7 = Data.unary k := (hb.frame 7 (by decide)).trans (by
    simp [t,ops,opsRun,Op.apply,h7,Data.unary,Data.right])
  by_cases h : x=u
  · let out := (Op.pair (5 : Fin 12) 4 5).apply b
    have ha : Exec addIfEqual b out 2 := Exec.branch_pair (by simpa [h,Data.bit] using hb2) (Exec.op _ b)
    exact ⟨out,_,Exec.seq he (Exec.seq hb ha),by omega,by simp [out,Op.apply,h,hb4,hb5,Data.unary],
      (ha.frame 6 (by decide)).trans hb6,(ha.frame 7 (by decide)).trans hb7⟩
  · have ha : Exec addIfEqual b b 2 := Exec.branch_nil (by simpa [h,Data.bit] using hb2) (Exec.skip _)
    exact ⟨b,_,Exec.seq he (Exec.seq hb ha),by omega,by simpa [h] using hb5,hb6,hb7⟩

theorem count_loop (k u a N : ℕ) (xs : List ℕ) (hk : k ≤ xs.length) (hx : ∀ x ∈ xs, x ≤ N) (s : Store 12)
    (h6 : s 6 = Data.list (xs.map Data.unary)) (h7 : s 7 = Data.unary k)
    (h10 : s 10 = Data.unary u) (h5 : s 5 = Data.unary a) (h4 : s 4 = .nil) :
    ∃ out c, Exec countLoop s out c ∧ c ≤ k*(7*N+24)+1 ∧ out 5 = Data.unary (a+(xs.take k).count u) := by
  induction k generalizing xs s a with
  | zero => exact ⟨s,1,Exec.loop_nil h7,by simp,by simpa using h5⟩
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      obtain ⟨b,cb,hh,hc,hb5,hb6,hb7⟩ := count_iteration x u k a xs s h6 h7 h10 h5 h4
      obtain ⟨out,co,ho,hco,hout⟩ := ih (if x=u then a+1 else a) xs (by simpa using hk)
        (fun y hy => hx y (by simp [hy])) b hb6 hb7 ((hh.frame 10 (by decide)).trans h10) hb5 ((hh.frame 4 (by decide)).trans h4)
      refine ⟨out,_,Exec.loop_pair h7 hh ho,?_,?_⟩
      · rw [Nat.succ_mul]; have := hx x (by simp); omega
      · by_cases heq : x=u <;> simpa [heq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hout

def positionCode : Code 12 := .seq (opsCode [.copy 0 9,.copy 1 8]) (.seq (lookupCode.rename (regs (by decide)))
  (.seq (opsCode [.copy 10 2,.copy 6 8,.copy 7 9,.clear 5,.clear 4]) countLoop))

theorem position_code (xs : List ℕ) (i N : ℕ) (hi : i < xs.length) (hx : ∀ x ∈ xs, x ≤ N) (s : Store 12)
    (h8 : s 8 = Data.list (xs.map Data.unary)) (h9 : s 9 = Data.unary i) :
    ∃ out c, Exec positionCode s out c ∧ c ≤ i*(7*N+28)+25 ∧ out 10 = Data.unary xs[i] ∧
      out 5 = Data.unary ((xs.take i).count xs[i]) := by
  let ops : List (Op 12) := [.copy 0 9,.copy 1 8]
  let t := opsRun ops s
  have ht : Exec (opsCode ops) s t 5 := opsCode_exec .. 
  obtain ⟨small,he,ho,_,_⟩ := lookupCode_exec i (xs.map Data.unary) (t ∘ regs (by decide))
    (by simp [t,ops,opsRun,Op.apply,h9,regs,Function.comp_apply]) (by simp [t,ops,opsRun,Op.apply,h8,regs,Function.comp_apply])
  obtain ⟨b,hb,hval⟩ := he.rename _ (regs_inj _) t rfl
  have hb2 : b 2 = Data.unary xs[i] := (congrFun hval 2).trans (by simpa [hi] using ho)
  let setup : List (Op 12) := [.copy 10 2,.copy 6 8,.copy 7 9,.clear 5,.clear 4]
  let d := opsRun setup b
  have hsetup : Exec (opsCode setup) b d 11 := opsCode_exec ..
  have hb8 := (hb.frame 8 (by decide)).trans ((ht.frame 8 (by decide)).trans h8)
  have hb9 := (hb.frame 9 (by decide)).trans ((ht.frame 9 (by decide)).trans h9)
  have hd10 : d 10 = Data.unary xs[i] := by simp [d,setup,opsRun,Op.apply,hb2]
  obtain ⟨out,c,hh,hc,ho⟩ := count_loop i xs[i] 0 N xs hi.le hx d (by simp [d,setup,opsRun,Op.apply,hb8])
    (by simp [d,setup,opsRun,Op.apply,hb9]) hd10 (by rfl) (by rfl)
  refine ⟨out,_,Exec.seq ht (Exec.seq hb (Exec.seq hsetup hh)),?_,(hh.frame 10 (by decide)).trans hd10,by simpa using ho⟩
  nlinarith only [hc]

end OptimalSorting.PositionMachine
