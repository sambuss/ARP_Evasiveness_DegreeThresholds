import DegreeThresholds
import Lean.Util.CollectAxioms

/-!
Check the dependency closure of every theorem in every imported
DegreeThresholds module. In particular, fail on sorryAx, Lean.ofReduceBool,
or any new axiom. Then display the hypotheses of the main results.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut modules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DegreeThresholds).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constants do
        if let .thmInfo thm := decl then
          names := names.push thm.name
  if names.isEmpty then throwError "No project declarations found"
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.size} theorem declarations across {modules} project module, including private and generated theorems."
  logInfo m!"Axioms in their dependency closure: {st.axioms}"

open Evasiveness
#check degree_threshold_evasive
#check degree_threshold_all_queries
#check atLeastDegree_certificate
#check degree_threshold_sharp
#check five_four_bounds
#check five_four_sharp
#print axioms fixedSum_zero
#print axioms degree_one_cycle
#print axioms degree_two_cycles
#print axioms evenSum_ne
#print axioms gap_sum_ne
#print axioms twoCycleSum_odd
#print axioms degree_threshold_evasive
#print axioms degree_threshold_all_queries
#print axioms atLeastDegree_certificate
#print axioms degree_threshold_sharp
#print axioms five_four_bounds
#print axioms five_four_sharp
