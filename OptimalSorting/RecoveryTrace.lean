import OptimalSorting.RepairMachine
import OptimalSorting.SampledCoarseRefinement

namespace OptimalSorting.RecoveryTrace
open Model GeneralizedSorting FairCompiler CallTrace
open RepairTape (observe)
variable {n : ℕ} {G : Graph n}

def path (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i : ℕ) :=
  let P := Repair.prediction pred
  observe h bits (repairLoop P (repairTrials n 6) (repairFuel n) (repairInitial P)) i

theorem path_next (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i : ℕ) :
    i≤(path h pred bits i).nextBit := RepairTape.next_ge .. 

theorem successful (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (i : ℕ) (s : RepairState n)
    (hs : (path h pred bits i).value=some s) :
    repairOutput s=some (Repair.hidden h).rank ∧ topSort s.known Finset.univ n=h.order := by
  let P := Repair.prediction pred
  let prog := repairLoop P (repairTrials n 6) (repairFuel n) (repairInitial P)
  have mem := RepairTape.observe_support h bits prog i
  change (path h pred bits i).value∈_ at mem; rw [hs] at mem
  obtain ⟨hi,full⟩ := repairLoop_support P (Repair.hidden h) _ _ _ (repairInitial_invariant ..) _ mem
  exact ⟨repairOutput_correct P _ _ hi (Repair.prediction_covers pred) full,RepairTape.complete_knowledge h pred s hi full⟩

theorem recover_run (h : Hidden G) (pred : Edge G → Bool) (bits : ℕ → Bool) (cap i : ℕ) (hp : 0<cap) :
    let z := path h pred bits i
    Model.run h bits (compile (fallback G) (Repair.recover pred) cap) i =
      ⟨h.order,z.queries+(if z.value.isSome then 0 else G.edges.length),z.nextBit-i⟩ := by
  let P := Repair.prediction pred
  let prog := repairLoop P (repairTrials n 6) (repairFuel n) (repairInitial P)
  let z := path h pred bits i
  have law := RepairTape.trace h bits prog cap i hp (fallback G) (Repair.finish G)
  change Model.run h bits (compile (fallback G) (Repair.recover pred) cap) i = (RepairTape.result z cap i).resume h bits i (fallback G) (Repair.finish G) at law
  rw [law]
  change _=Model.Run.mk h.order (z.queries+(if z.value.isSome then 0 else G.edges.length)) (z.nextBit-i)
  cases hx : z.value with
  | none => simp [RepairTape.result,Result.resume,hx,Repair.finish,SampledCoarseMachine.compiled_fixed,fallback_exact]
  | some s =>
    have ok := (successful h pred bits i s hx).1
    simp [RepairTape.result,Result.resume,hx,Repair.finish,ok,compile,Model.run,Repair.toList_exact]

end OptimalSorting.RecoveryTrace
