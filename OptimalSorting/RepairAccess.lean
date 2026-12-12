import OptimalSorting.RepairIteration
import OptimalSorting.RepairStateMachine
import GeneralizedSorting.MachineMaximum
import GeneralizedSorting.MachineEquality

namespace OptimalSorting.RepairProcedures
open GeneralizedSorting GeneralizedSorting.Machine
open OptimalSorting.RepairStateMachine (mask)
open OptimalSorting.EdgeMatrixMachine (matrix)
variable {n : ℕ}

def low {r : ℕ} (h : r≤31) : Fin r → Fin 32 := Fin.castLE (by omega)
theorem low_inj {r : ℕ} (h : r≤31) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 32 => j.val) e)

def call {r : ℕ} (hr : r≤31) (args : List (Op 32)) (code : Code r) (out : Fin r) (cost : Budget) : Proc :=
  ⟨.seq (opsCode args) (.seq (code.rename (low hr)) (.op (.copy 0 (low hr out)))),.const (2*args.length+4)+cost⟩

theorem call_ok {r : ℕ} (hr : r≤31) (args : List (Op 32)) (code : Code r) (out : Fin r) (cost : Budget) (x y : Data)
    (frame : (31:Fin 32)∉(opsCode args).writes)
    (law : ∀ s : Store 32, s 0=x → ∃ t c, Exec code (opsRun args s ∘ low hr) t c ∧ c≤cost.eval n ∧ t out=y) :
    Computes (call hr args code out cost) n x y := by
  intro s hs
  let a := opsRun args s
  have ha := opsCode_exec args s
  obtain ⟨t,c,ht,hc,ho⟩ := law s hs
  obtain ⟨b,hb,r⟩ := ht.rename _ (low_inj _) a rfl
  have h31 : (31:Fin 32)∉(code.rename (low hr)).writes := by
    rw [Code.rename_writes]; intro h; obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
    have := congrArg (fun v : Fin 32 => v.val) eq
    change j.val=31 at this; omega
  let z := (Op.copy (0:Fin 32) (low hr out)).apply b
  have hz : Exec (.op (.copy 0 (low hr out))) b z 1 := .op _ _
  exact ⟨z,_,Exec.seq ha (Exec.seq hb hz),by change _≤2*args.length+4+cost.eval n; omega,
    (congrFun r out).trans ho,(hb.frame 31 h31).trans (ha.frame 31 frame)⟩

def binaryArgs : List (Op 32) := [.right 1 0,.left 0 0]
def lookup (limit : Budget := .size) : Proc := call (by decide) binaryArgs lookupCode 2 (4*limit+3)
def equal : Proc := call (by decide) binaryArgs equalityCode 2 (7*.size+10)
def writeArgs : List (Op 32) := [.right 1 0,.right 2 1,.left 1 1,.left 0 0]
def write : Proc := call (by decide) writeArgs writeCode 1 (14*.size+9)

theorem lookup_ok (limit : Budget) (j : ℕ) (xs : List Data) (hj : j≤limit.eval n) :
    Computes (lookup limit) n (.pair (Data.unary j) (Data.list xs)) (xs[j]?.getD .nil) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun binaryArgs s ∘ low (r:=3) (by decide)
  obtain ⟨t,h,h2,_,_⟩ := lookupCode_exec j xs a (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.left])
    (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.right])
  exact ⟨t,_,h,by change 4*j+3≤4*limit.eval n+3; omega,h2⟩

theorem equal_ok (i j : Fin n) : Computes equal n (.pair (Data.unary i.val) (Data.unary j.val)) (Data.bit (decide (i=j))) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun binaryArgs s ∘ low (r:=4) (by decide)
  obtain ⟨t,c,h,hc,h2⟩ := equalityCode_exec i.val j.val a (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.left])
    (by simp [a,binaryArgs,low,opsRun,Op.apply,hx,Data.right])
  exact ⟨t,c,h,by change c≤7*n+10; have := i.isLt; omega,by simpa [Fin.ext_iff] using h2⟩

theorem write_ok (i : Fin n) (xs : List Data) (v : Data) (hi : i.val<xs.length) :
    Computes write n (.pair (Data.unary i.val) (.pair (Data.list xs) v)) (Data.list (xs.set i.val v)) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun writeArgs s ∘ low (r:=5) (by decide)
  obtain ⟨t,h,h1⟩ := writeCode_set_exec i.val xs v a hi (by simp [a,writeArgs,low,opsRun,Op.apply,hx,Data.left])
    (by simp [a,writeArgs,low,opsRun,Op.apply,hx,Data.left,Data.right]) (by simp [a,writeArgs,low,opsRun,Op.apply,hx,Data.right])
  exact ⟨t,_,h,by change 14*i.val+9≤14*n+9; have := i.isLt; omega,h1⟩

theorem mask_ok (S : Finset (Fin n)) (u : Fin n) : Computes (lookup .size) n (.pair (Data.unary u.val) (mask S)) (Data.bit (decide (u∈S))) := by
  simpa only [remainingBits_lookup] using lookup_ok (n:=n) .size u.val ((remainingBits S).map Data.bit) u.isLt.le

def reachArgs : List (Op 32) := [.left 12 0,.right 0 0,.left 13 0,.right 0 0,.left 16 0,.right 0 0,.left 17 0,.right 18 0]
def reach : Proc := call (by decide) reachArgs processedReachCode 2 (12*.size^3+33*.size^2+62*.size+56)

theorem reach_ok (Q : Finset (Fin n × Fin n)) (A : Finset (Fin n)) (u v : Fin n) :
    Computes reach n (.pair (matrix Q) (.pair (mask A) (.pair (Data.unary u.val) (.pair (Data.unary n) (Data.unary v.val)))))
      (Data.bit (decide (processedReach Q A u v))) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun reachArgs s ∘ low (r:=19) (by decide)
  apply processedReachCode_correct Q A u v a <;> simp [matrix,mask,a,reachArgs,low,opsRun,Op.apply,hx,Data.left,Data.right]

def maxArgs : List (Op 32) := [.left 12 0,.right 0 0,.left 13 0,.right 0 0,.left 17 0,.right 22 0]
def maximum : Proc := call (by decide) maxArgs maximumCode 27 (12*.size^5+33*.size^4+62*.size^3+83*.size^2+38*.size+9)

theorem maximum_ok (Q : Finset (Fin n × Fin n)) (A T : Finset (Fin n)) :
    Computes maximum n (.pair (matrix Q) (.pair (mask A) (.pair (Data.unary n) (mask T))))
      (Data.optionUnary ((repairMaximum Q A T).map Fin.val)) := by
  apply call_ok _ _ _ _ _ _ _ (by decide)
  intro s hx
  let a := opsRun maxArgs s ∘ low (r:=29) (by decide)
  obtain ⟨t,c,h,hc,h27⟩ := maximumCode_correct Q A T a (by simp [matrix,a,maxArgs,low,opsRun,Op.apply,hx,Data.left])
    (by simp [mask,a,maxArgs,low,opsRun,Op.apply,hx,Data.left,Data.right]) (by simp [a,maxArgs,low,opsRun,Op.apply,hx,Data.left,Data.right])
    (by simp [mask,a,maxArgs,low,opsRun,Op.apply,hx,Data.right])
  exact ⟨t,c,h,hc.trans_eq (maximumBudget_polynomial n),h27⟩

end OptimalSorting.RepairProcedures
