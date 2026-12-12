import OptimalSorting.HighProbabilityGuardRAM
import OptimalSorting.HighProbabilitySorting
import OptimalSorting.SorterMachine

/-! The repair machine for a validated direction matrix. It interrupts the physical
comparison device at the public cap, discards a failed attempt, and computes the
certified topological order in the success branch. -/
namespace OptimalSorting.HighProbability.RepairRAM
open Model GeneralizedSorting Machine QueryRAM Polynomial SorterMachine
open GuardMachine (guard remaining live old)
open RepairTape (observe)
open FillMachine (readDirection)
variable {n : ℕ} {G : Graph n}

private theorem limited {N : ℕ} {H : Input N} {α : Type} (p : QueryProgram H α) (oracle : Query H → Bool)
    (bits : ℕ → Fin 2) (i b : ℕ) :
    let full := p.run oracle bits i
    let z := (p.limit b).run oracle bits i
    z.queries=min full.queries b ∧ z.value=(if full.queries≤b then some full.value else none) ∧
      (full.queries≤b → z.nextBit=full.nextBit) := by
  induction p generalizing i b with
  | ret => simp [QueryProgram.limit,QueryProgram.run]
  | flip f ih => exact ih (bits i) (i+1) b
  | ask q f ih =>
    let z := (f (oracle q)).run oracle bits i
    cases b with
    | zero => simp [QueryProgram.limit,QueryProgram.run]
    | succ b =>
      obtain ⟨price,val,cursor⟩ := ih (oracle q) i b
      simp only [QueryProgram.limit,QueryProgram.run,Nat.add_le_add_iff_right]
      rw [price,val]; exact ⟨by omega,rfl,cursor⟩

def path (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i : ℕ) :=
  let P := Repair.prediction pred
  observe h bits (repairLoop P (repairTrials n 3) (repairFuel n) (repairInitial P)) i

theorem success_order (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i : ℕ) (s : RepairState n)
    (hs : (path h pred bits i).value=some s) :
    repairOutput s=some (Repair.hidden h).rank ∧ topSort s.known Finset.univ n=h.order := by
  let P := Repair.prediction pred
  let prog := repairLoop P (repairTrials n 3) (repairFuel n) (repairInitial P)
  have mem := RepairTape.observe_support h bits prog i
  change (path h pred bits i).value∈_ at mem; rw [hs] at mem
  obtain ⟨hi,full⟩ := repairLoop_support P (Repair.hidden h) _ _ _ (repairInitial_invariant ..) _ mem
  exact ⟨repairOutput_correct P _ _ hi (Repair.prediction_covers pred) full,RepairTape.complete_knowledge h pred s hi full⟩

theorem capped_result (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i a : ℕ) :
    let z := path h pred bits i
    let B := repairCap n 3 a
    let v := observe h bits (repairAttempt pred 3 a) i
    v.queries=min z.queries B ∧ v.value.map Repair.toList = (if z.queries≤B then z.value.map (fun _ => h.order) else none) ∧
      (z.queries≤B → v.nextBit=z.nextBit) := by
  let P := Repair.prediction pred
  let prog := repairLoop P (repairTrials n 3) (repairFuel n) (repairInitial P)
  let B := repairCap n 3 a
  have cap := limited prog (fun q => q.answer (Repair.hidden h)) (SamplerWork.coinTape bits) i B
  change (observe h bits (prog.limit B) i).queries=_ ∧ (observe h bits (prog.limit B) i).value=
    (if (path h pred bits i).queries≤B then some (path h pred bits i).value else none) ∧ _ at cap
  dsimp only; unfold repairAttempt cappedRepair
  rw [RepairTape.observe_map]; dsimp only
  refine ⟨cap.1,?_,cap.2.2⟩
  change ((observe h bits (prog.limit B) i).value.join.bind repairOutput).map Repair.toList = _
  rw [cap.2.1]
  by_cases within : (path h pred bits i).queries≤B
  · simp only [within,if_true,Option.join_some,show repairCap n 3 a=B from rfl]
    cases hz : (path h pred bits i).value with
    | none => rfl
    | some s => simp [(success_order h pred bits i s hz).1,Repair.toList_exact]
  · rw [if_neg within,if_neg within]; rfl

/-- The scoped guarded run uses registers 76 and 77 for the remaining physical
query allowance and live flag. The caller supplies a predicted direction matrix. -/
def repairBlock : Block 78 := guard (RepairMachine.WithConfidence.code 3)

theorem guarded_exec : ∃ F : Polynomial ℕ, ∀ {n : ℕ} {G : Graph n} (S : Finset (Arc n)) (h : Hidden G)
    (bits : ℕ → Bool) (i q a : ℕ) (s : Store 78),
    s 70=Data.unary n → s 69=DenseNodeMachine.edges (Repair.allEdges G) → s 71=EdgeMatrixMachine.matrix S →
    s 76=Data.unary (repairCap n 3 a) → s 77=Data.bit true →
    let pred := readDirection (G:=G) S
    let z := path h pred bits i
    let v := observe h bits (repairAttempt pred 3 a) i
    ∃ out j d, BlockExec (Repair.graph G) (fun e => e.answer (Repair.hidden h)) (SamplerWork.coinTape bits)
      0 1 13 repairBlock s i q out j (q+v.queries) d ∧ d≤F.eval n ∧
      (if z.queries≤repairCap n 3 a then j=v.nextBit ∧ out 77=Data.bit true ∧
        out 0=RepairEffects.optionData RepairProcedures.packed z.value else out 77=.nil ∧ i≤j ∧ j≤z.nextBit) := by
  obtain ⟨F,hF⟩ := RepairMachine.WithConfidence.code_exec 3 (by decide)
  refine ⟨8*F,?_⟩; intro n G S h bits i q a s hn hE hS gas flag pred z v
  obtain ⟨f,c,he,hc,f0⟩ := hF S h bits i q (s ∘ old) hn hE hS
  let B := repairCap n 3 a
  have gs : s remaining = Data.unary (q+B-q) := by simpa [B] using gas
  obtain ⟨out,j,d,ho,hd,ret⟩ := GuardMachine.guard_exec he (q+B) (Nat.le_add_right ..) s rfl gs flag
  have law := capped_result h pred bits i a
  have count : min (q+z.queries) (q+B) = q+v.queries := by rw [Nat.add_min_add_left]; exact congrArg (q+·) law.1.symm
  change BlockExec _ _ _ _ _ _ repairBlock s i q out j (min (q+z.queries) (q+B)) d at ho
  rw [count] at ho
  refine ⟨out,j,d,ho,hd.trans (by simpa using Nat.mul_le_mul_left 8 hc),?_⟩
  change GuardMachine.Returns (q+B) f i z.nextBit (q+z.queries) out j at ret
  unfold GuardMachine.Returns at ret
  by_cases yes : z.queries ≤ B
  · rw [if_pos (Nat.add_le_add_left yes q)] at ret
    rw [if_pos yes]
    exact ⟨ret.2.2.2.trans (law.2.2 yes).symm,ret.2.2.1,(congrFun ret.1 0).trans f0⟩
  · rw [if_neg (by omega : ¬q+z.queries≤q+B)] at ret
    rw [if_neg yes]; exact ret.2

end OptimalSorting.HighProbability.RepairRAM
