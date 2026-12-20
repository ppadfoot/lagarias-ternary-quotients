import TernaryProof
import Lean

/-! Inspect every local theorem declaration, including private and generated
ones. This uses Lean's own dependency traversal. No stored verdict is read. -/
open Lean in
run_cmd do
  let env ← getEnv
  let ours : List String := ["TernaryProof", "Balance", "Digits", "Cone", "Band", "Counting", "Upper", "Asymptotic", "Main", "Delay", "Primitive", "Periodic", "Returns", "CarryGraph", "Streams", "Coding", "Dichotomy", "Residue", "Branch", "Denominator", "ClosedWalk", "Unified", "Kraft", "Content", "Branching", "Packing", "Polynomial", "TwoExponents", "Classification", "Local", "Types", "CantorQuotients", "Shell", "Order", "Weight", "PackBound", "LossAux", "Loss", "Slow", "Tail", "HarmonicShell", "LossEffective", "LossSeries", "SieveCore", "SieveLift", "Sieve13", "Limits", "LimitsComparison", "DensityLift", "DensityUnit", "MetricBase", "VarLen", "MetricTree", "MetricLower", "MetricUpper", "Variable", "MetricDimension", "MetricPadic", "MetricConstant", "MetricExact", "Lagarias", "Examples", "SieveSquarefree", "LimitsEnvelope", "LimitsShifts", "LimitsComplete", "MetricBudget", "MetricCriterion", "RealTrace", "ZeroCut", "ShiftFacts", "PolyBridge", "FourCycle"]
  let mut names : Array Name := #[]
  let mut found : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless ours.contains m.toString do continue
    found := found + 1
    let mod := env.header.moduleData[i]!
    for c in mod.constants do
      if c.isTheorem then names := names.push c.name
  unless found == ours.length do throwError "expected {ours.length} local modules, found {found}"
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  IO.println s!"Local modules checked: {found}"
  IO.println s!"Kernel theorem declarations including generated lemmas: {names.size}"
  IO.println s!"Axioms: {state.axioms.toList.map Name.toString |>.mergeSort}"
