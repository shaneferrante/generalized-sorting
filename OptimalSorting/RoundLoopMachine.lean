import OptimalSorting.OrdinaryRoundRAM
import OptimalSorting.MappedCallTrace

/-! Execute a data-dependent prediction update for a unary number of rounds.
A rejected draw exits the loop with the original failure cursor. -/
namespace OptimalSorting.RoundLoopMachine
open Model Incidences Finset GeneralizedSorting GeneralizedSorting.Machine QueryRAM
open CallTrace
open OrdinaryRoundMachine (State decode Inputs Returned)
variable {n : ℕ} {G : Graph n}

def low : Fin 81 → Fin 82 := Fin.castLE (by decide)
theorem low_inj : Function.Injective low := fun _ _ e => Fin.ext (congrArg (fun j : Fin 82 => j.val) e)
def tick : Code 82 := .op (.right 81 81)
def stop : Code 82 := .branch 2 (.op (.clear 81)) .skip
def body (step : Block 81) : Block 82 := .seq (.base (.pure tick)) (.seq (step.rename low) (.base (.pure stop)))
def code (step : Block 81) : Block 82 := .loop 81 (body step)

def program (step : Partial.Prediction G → FiniteProgram G (Partial.Prediction G)) :
    ℕ → Partial.Prediction G → FiniteProgram G (Partial.Prediction G)
  | 0,z => .done z
  | k+1,z => (step z).bind (program step k)

def result (step : State G → ℕ → ℕ → Result (State G)) : ℕ → State G → ℕ → ℕ → Result (State G)
  | 0,z,cap,i => CallTrace.pure z cap i
  | k+1,z,cap,i =>
    let v := step z cap i
    v.bind (fun x => result step k x v.cap v.next)

theorem source_succ (step : Partial.Prediction G → FiniteProgram G (Partial.Prediction G)) (k : ℕ) (z : Partial.Prediction G) :
    program step (k+1) z = (program step k z).bind step := by
  induction k generalizing z with
  | zero =>
    change (step z).bind FiniteProgram.done=step z
    induction step z with
    | done => rfl
    | ask e f ih => simp [FiniteProgram.bind,ih]
    | draw d hd f ih => simp [FiniteProgram.bind,ih]
  | succ k ih => simp only [program,ColumnDraw.bind_assoc]; congr 1; funext v; exact ih v

theorem prepare_eq (F : Finset (Edge G)) (cut k : ℕ) : Preparation.prepare F cut k =
    program (Preparation.step cut) k (decode (F,∅)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Preparation.prepare,ih,source_succ]

theorem rounds_eq (f : Schedule.Predictor G) (F : Finset (Edge G)) (cut k : ℕ) :
    Schedule.rounds f cut F k=program (Schedule.advance f cut) k (decode (F,∅)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Schedule.rounds,ih,source_succ]

structure Step (cut maxCap work growth : ℕ) (h : Hidden G) (bits : ℕ → Bool) (block : Block 81)
    (src : Partial.Prediction G → FiniteProgram G (Partial.Prediction G)) (step : State G → ℕ → ℕ → Result (State G)) : Prop where
  bound : ∀ z cap i, (step z cap i).cap≤cap+growth
  exec : ∀ z cap i asks, cap≤maxCap → ∀ s, Inputs z cut cap s →
    let v := step z cap i
    Traces (src (decode z)) h bits cap i (v.map decode) ∧ i≤v.next ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 block
        s i asks t v.next (asks+v.queries) c ∧ c≤work ∧ Returned v t ∧ t 76=s 76 ∧ t 80=s 80

theorem loop_exec {cut maxCap work growth : ℕ} {h : Hidden G} {bits : ℕ → Bool} {block : Block 81}
    {src : Partial.Prediction G → FiniteProgram G (Partial.Prediction G)} {step : State G → ℕ → ℕ → Result (State G)}
    (spec : Step cut maxCap work growth h bits block src step) (k : ℕ) (z : State G) (cap i asks : ℕ)
    (budget : cap+k*growth≤maxCap) (s : Store 82) (hs : Inputs z cut cap (s ∘ low)) (h81 : s 81=Data.unary k) (h2 : s 2=Data.bit true) :
    let v := result step k z cap i
    Traces (program src k (decode z)) h bits cap i (v.map decode) ∧ i≤v.next ∧ v.cap≤cap+k*growth ∧
      ∃ t c, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits) 0 1 13 (code block)
        s i asks t v.next (asks+v.queries) c ∧ c≤k*(work+8)+1 ∧ Returned v (t ∘ low) ∧ t 76=s 76 ∧ t 80=s 80 := by
  induction k generalizing z cap i asks s with
  | zero =>
    refine ⟨@traces_pure _ _ _ _ _ _ _ _,le_rfl,by simp [result,CallTrace.pure],s,1,.loop_nil h81,by simp,⟨hs.allowance,h2,?_⟩,rfl,rfl⟩
    rintro y ⟨⟩; exact ⟨hs.pending,hs.direction⟩
  | succ k ih =>
    let v := step z cap i
    let f := fun x => result step k x v.cap v.next
    change Traces ((src (decode z)).bind _) h bits cap i ((v.bind f).map decode) ∧ i≤(v.bind f).next ∧ (v.bind f).cap≤_ ∧
      ∃ t c, BlockExec _ _ _ _ _ _ _ _ _ _ t (v.bind f).next (asks+(v.bind f).queries) c ∧ c≤_ ∧ Returned (v.bind f) (t ∘ low) ∧ _
    rw [Nat.succ_mul k] at budget
    let a := (Op.right (81:Fin 82) 81).apply s
    have ha : Exec tick s a 1 := .op _ _
    have a81 : a 81=Data.unary k := by simp [a,Op.apply,h81,Data.unary,Data.right]
    have ain : Inputs z cut cap (a ∘ low) := ⟨hs.vertices,hs.pending,hs.direction,hs.allowance,hs.cutoff⟩
    obtain ⟨law,hi,u,c,hu,hc,ret,u76,u80⟩ := spec.exec z cap i asks (by omega) _ ain
    obtain ⟨b,hb,r⟩ := hu.rename _ low_inj a rfl
    have ret' : Returned v (b ∘ low) := r ▸ ret
    have b76 : b 76=s 76 := (congrFun r 76).trans u76
    have b80 : b 80=s 80 := (congrFun r 80).trans u80
    have b81 : b 81=Data.unary k := (hb.frame 81 (by
      rw [Block.rename_writes]; intro hm; obtain ⟨w,_,eq⟩ := mem_image.mp hm
      exact (Nat.ne_of_lt w.isLt) (congrArg Fin.val eq))).trans a81
    have vcap : v.cap≤cap+growth := spec.bound z cap i
    cases hx : v.value with
    | none =>
      have flag : b 2=.nil := by simpa [hx,Data.bit] using ret'.flag
      let t := (Op.clear (81:Fin 82)).apply b
      have ht : Exec stop b t 2 := Exec.branch_nil flag (.op _ _)
      have done : t 81=.nil := rfl
      have hr := BlockExec.loop_pair h81 (BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (.base (.pure ht _)))) (BlockExec.loop_nil done)
      have hl : Traces ((src (decode z)).bind (program src k)) h bits cap i ((v.bind f).map decode) :=
        @Traces.bind_mapped _ _ _ _ _ _ _ _ _ _ _ v decode decode law hi (program src k) f (fun x hy => by simp [hx] at hy)
      simp only [Result.bind,hx] at hl ⊢
      refine ⟨@hl,hi,by rw [Nat.succ_mul k]; omega,t,_,hr,?_,⟨ret'.cap,?_,?_⟩,b76,b80⟩
      · rw [Nat.succ_mul k]; omega
      · simpa [hx,Data.bit] using flag
      · simp
    | some x =>
      have flag : b 2=Data.bit true := by simpa [hx] using ret'.flag
      have ht : Exec stop b b 2 := Exec.branch_pair flag (.skip b)
      obtain ⟨pend,direc⟩ := ret'.value x hx
      have bin : Inputs x cut v.cap (b ∘ low) := ⟨b76.trans hs.vertices,pend,direc,ret'.cap,b80.trans hs.cutoff⟩
      obtain ⟨ltail,hj,hcap,t,l,htail,hl,tr,t76,t80⟩ := ih x v.cap v.next (asks+v.queries) (by omega) b bin b81 flag
      have law' := @Traces.bind_mapped _ _ _ _ _ _ _ _ _ _ _ v decode decode law hi (program src k) f (fun y hy => by
        obtain rfl := Option.some.inj (hx.symm.trans hy); exact ⟨@ltail,hj⟩)
      have run := BlockExec.loop_pair h81 (BlockExec.seq (.base (.pure ha i)) (BlockExec.seq hb (.base (.pure ht _)))) htail
      refine ⟨@law',?_,?_,t,1+(1+1+(1+c+2))+l,?_,?_,?_,t76.trans b76,t80.trans b80⟩
      · simpa only [Result.bind,hx] using hi.trans hj
      · simp only [Result.bind,hx]; rw [Nat.succ_mul k]; exact hcap.trans (by omega)
      · simpa only [Result.bind,hx,Nat.add_assoc] using run
      · rw [Nat.succ_mul k]; omega
      · simp only [Result.bind,hx]; exact ⟨tr.cap,tr.flag,tr.value⟩

end OptimalSorting.RoundLoopMachine
