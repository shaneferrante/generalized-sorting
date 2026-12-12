import OptimalSorting
import Lean.Util.CollectAxioms

/-! Check transitive kernel dependencies of all public project theorems in the library. -/
open Lean in
run_cmd do
  let env ← getEnv
  let claims := env.constants.toList.filterMap fun (name, info) =>
    if (`OptimalSorting).isPrefixOf name && info matches .thmInfo _ then some name else none
  unless claims.contains ``OptimalSorting.SorterMachine.theorem_one do
    throwError "the library does not export the end-to-end proof of Theorem 1"
  unless claims.contains ``OptimalSorting.HighProbability.high_probability_queries do
    throwError "the library does not export the unconditional high-probability query theorem"
  let (_, state) := (((claims.forM Lean.CollectAxioms.collect).run env).run {})
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"
  logInfo m!"Audited {claims.length} project theorems; kernel axioms: {state.axioms}"
