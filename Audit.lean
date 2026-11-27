import GraphBurning
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Fail if any reported theorem depends on an axiom outside the standard
classical Lean foundation, including a proof placeholder or a native oracle. -/
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [``GraphBurning.fixed_slater, ``GraphBurning.fixed_burning,
    ``GraphBurning.refutes_rank16, ``GraphBurning.refutes_rank54,
    ``GraphBurning.slaterWitness_iff_top_degrees]
  for result in results do
    let dependencies ← collectAxioms result
    let extra := dependencies.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result}: unexpected axioms {extra}"
    logInfo m!"{result} verified with {dependencies.toList}"
