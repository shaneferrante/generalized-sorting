import OptimalSorting.OrdinaryPredictorState
import OptimalSorting.PredictionMergeMachine

/-! A stopped ordinary round used in dense preparation and in the finishing
schedule. The state stores the pending physical edges and a direction matrix. -/
namespace OptimalSorting.OrdinaryRoundMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open EdgeMatrixMachine (matrix)
open DenseNodeMachine (edges)
open CallTrace Polynomial
variable {n : ℕ} {G : Graph n}

abbrev State (G : Graph n) := Finset (Edge G) × Finset (Arc n)
def decode (z : State G) : Partial.Prediction G := ⟨z.1,fun e => decide (e.val∈z.2)⟩
def update (z : State G) (x : OrdinaryPredictorMachine.Output G) : State G := ⟨x.1,PredictionMergeMachine.replace z.2 z.1 x.2⟩

theorem decode_update (z : State G) (x : OrdinaryPredictorMachine.Output G) (hx : x.1⊆z.1) :
    decode (update z x) = Preparation.merge (decode z) (OrdinaryPredictorMachine.decode x) := by
  unfold decode update Preparation.merge OrdinaryPredictorMachine.decode
  congr 1
  · exact (inter_eq_left.mpr hx).symm
  · funext e; exact PredictionMergeMachine.replace_spec z.2 z.1 x.2 e

def result (z : State G) (cut cap i : ℕ) (h : Hidden G) (bits : ℕ → Bool) :=
  if cut≤z.1.card ⌈/⌉ n then (OrdinaryPredictorMachine.result z.1 h bits cap i).map (update z) else CallTrace.pure z cap i

def low {r : ℕ} (h : r≤81) : Fin r → Fin 81 := Fin.castLE h
theorem low_inj {r : ℕ} (h : r≤81) : Function.Injective (low h) :=
  fun _ _ e => Fin.ext (congrArg (fun j : Fin 81 => j.val) e)

structure Inputs (z : State G) (cut cap : ℕ) (s : Store 81) : Prop where
  vertices : s 76=Data.unary n
  pending : s 77=edges z.1
  direction : s 78=matrix z.2
  allowance : s 79=Data.unary cap
  cutoff : s 80=Data.unary cut

structure Returned (v : Result (State G)) (s : Store 81) : Prop where
  cap : s 79=Data.unary v.cap
  flag : s 2=Data.bit v.value.isSome
  value : ∀ z, v.value=some z → s 77=edges z.1 ∧ s 78=matrix z.2

def guard : Code 81 := .seq (opsCode [.copy 7 76,.copy 8 77]) (.seq (WidthMachine.code.rename (low (by decide)))
  (.seq (opsCode [.copy 2 11,.copy 21 80]) (ThresholdMachine.compare.rename (low (by decide)))))
def skipOps : List (Op 81) := [.clear 2,.pair 2 2 2]
def install : List (Op 81) := [.pair 74 79 77,.pair 74 76 74]
def mergeOps : List (Op 81) := [.copy 64 76,.copy 65 78,.copy 66 77,.left 77 0,.right 67 0]
def storeOps : List (Op 81) := [.copy 78 51,.clear 2,.pair 2 2 2]
def mergeCode : Code 81 := .seq (opsCode mergeOps) (.seq (PredictionMergeMachine.code.rename (low (by decide))) (opsCode storeOps))
def finish : Code 81 := .seq (.op (.copy 79 1)) (.branch 2 .skip mergeCode)
def active : Block 81 := .seq (.base (.pure (opsCode install))) (.seq (OrdinaryPredictorMachine.code.rename (low (by decide))) (.base (.pure finish)))
def code : Block 81 := .seq (.base (.pure guard)) (.branch 2 (.base (.pure (opsCode skipOps))) active)

theorem guard_exec (z : State G) (cut cap : ℕ) (s : Store 81) (hs : Inputs z cut cap s) :
    let D := z.1.card ⌈/⌉ n
    ∃ t c, Exec guard s t c ∧ c≤WidthMachine.budget n z.1.card+5*D+28 ∧ t 2=Data.bit (decide (cut≤D)) := by
  let xs := ((edgeList z.1).map Subtype.val).map SplitMachine.arcData
  have len : xs.length=z.1.card := by simp [xs,edgeList_length]
  let a := opsRun [.copy 7 76,.copy 8 77] s
  have ha : Exec (opsCode [.copy 7 76,.copy 8 77]) s a 5 := opsCode_exec ..
  obtain ⟨u,c,hu,hc,u11⟩ := WidthMachine.code_exec xs n (a ∘ low (r:=19) (by decide)) (by exact hs.pending) (by exact hs.vertices)
  obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) a rfl
  rw [len] at hc u11
  let d := opsRun [.copy 2 11,.copy 21 80] b
  have hd : Exec (opsCode [.copy 2 11,.copy 21 80]) b d 5 := opsCode_exec ..
  obtain ⟨u,k,hu,hk,u2⟩ := ThresholdMachine.compare_exec cut (z.1.card ⌈/⌉ n) (d ∘ low (r:=26) (by decide))
    (by exact (hb.frame 80 (by decide)).trans hs.cutoff) (by exact (congrFun r 11).trans u11)
  obtain ⟨t,ht,r'⟩ := hu.rename _ (low_inj _) d rfl
  exact ⟨t,_,Exec.seq ha (Exec.seq hb (Exec.seq hd ht)),by omega,(congrFun r' 2).trans u2⟩

set_option maxRecDepth 20000 in
theorem finish_exec (z : State G) (h : Hidden G) (bits : ℕ → Bool) (cap i : ℕ) (s : Store 81)
    (hs : s 76=Data.unary n) (hf : s 77=edges z.1) (hr : s 78=matrix z.2)
    (hv : OrdinaryPredictorMachine.Returned (OrdinaryPredictorMachine.result z.1 h bits cap i) (s ∘ low (by decide))) :
    let v := OrdinaryPredictorMachine.result z.1 h bits cap i
    ∃ t c, Exec finish s t c ∧ c≤PredictionMergeMachine.budget n z.1.card+25 ∧ Returned (v.map (update z)) t := by
  let v := OrdinaryPredictorMachine.result z.1 h bits cap i
  change ∃ t c, Exec finish s t c ∧ c≤PredictionMergeMachine.budget n z.1.card+25 ∧ Returned (v.map (update z)) t
  let a := (Op.copy (79:Fin 81) 1).apply s
  have ha : Exec (.op (.copy 79 1)) s a 1 := .op _ _
  have flag : a 2=Data.bit v.value.isSome := hv.flag
  cases hx : v.value with
  | none =>
    exact ⟨a,_,Exec.seq ha (Exec.branch_nil (by simpa [hx,Data.bit] using flag) (.skip a)),by omega,
      hv.cap,by simpa [Result.map,hx] using flag,by simp [Result.map,hx]⟩
  | some x =>
    have h0 : a 0=OrdinaryPredictorMachine.packet x := hv.output x hx
    let d := opsRun mergeOps a
    have hd : Exec (opsCode mergeOps) a d 11 := opsCode_exec ..
    have d77 : d 77=edges x.1 := by
      change (a 0).left=_
      rw [h0]; exact (DenseNodeMachine.edges_eq _).symm
    have d67 : d 67=Data.list (x.2.map fun v => Data.unary v.val) := by change (a 0).right=_; rw [h0]; rfl
    obtain ⟨u,c,hu,hc,u51⟩ := PredictionMergeMachine.code_exec z.2 z.1 x.2 (OrdinaryPredictorMachine.output_spec z.1 h bits cap i x hx).2
      (d ∘ low (r:=76) (by decide)) (by exact hs) (by exact hr) (by exact hf) (by exact d67)
    obtain ⟨b,hb,r⟩ := hu.rename _ (low_inj _) d rfl
    let t := opsRun storeOps b
    have ht : Exec (opsCode storeOps) b t 7 := opsCode_exec ..
    have hi := Exec.seq ha (Exec.branch_pair (a:=.skip) (by simpa [hx,Data.bit] using flag) (Exec.seq hd (Exec.seq hb ht)))
    refine ⟨t,_,hi,by omega,(hb.frame 79 (castLE_not_mem_writes (by decide) _ _ (by decide))).trans hv.cap,?_,?_⟩
    · simp [t,storeOps,opsRun,Op.apply,Result.map,hx,Data.bit]
    · intro y hy
      obtain rfl : update z x=y := by simpa [Result.map,hx] using hy
      exact ⟨(hb.frame 77 (castLE_not_mem_writes (by decide) _ _ (by decide))).trans d77,(congrFun r 51).trans u51⟩

end OptimalSorting.OrdinaryRoundMachine
