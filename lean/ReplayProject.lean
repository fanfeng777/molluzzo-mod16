import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Replay all safe project declarations into Init + Std, with no project imports.
The audit also collects the dependencies of every project theorem at once.
Run this program after building Audit.lean, with LEAN_PATH set to the
directory containing the project .olean files.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}, {module := `Std}] {} (trustLevel := 0)
  let full ← importModules #[{module := `Audit}] {} (trustLevel := 0)
  let project := [`Counting, `Definition, `Second, `Formula, `Ends, `EndCount, `PrefixRelation, `PeriodLower, `ShortDelay, `Packed, `Checks, `Criterion, `Records, `Molluzzo16, `Reductions, `Results, `Conclusions, `Summation, `Audit]
  for m in full.header.modules do
    if (base.getModuleIdx? m.module).isNone && !project.contains m.module then
      throw <| IO.userError s!"Unexpected imported module: {m.module}"
  let mut extra : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let mut auxiliaries := 0
  for (n, c) in full.constants.toList do
    if !base.constants.contains n then
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Unverified theorem: {n}"
        if let .axiomInfo _ := c then throw <| IO.userError s!"Unverified axiom: {n}"
        auxiliaries := auxiliaries + 1
        IO.println s!"Compiler auxiliary excluded from replay: {n}"
      else
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"Unexpected project axiom: {n}"
        extra := extra.insert n c
        if let .thmInfo _ := c then thms := thms.push n
  let goals := [`molluzzo16_topRow, `least_period16, `Tables16.all_rows,
    `Representative.plane_partition, `Earlier.truncation, `Ends.progression,
    `Explicit16.frequency, `molluzzo16_divisibility, `Earlier.not_strong8,
    `Ends.count_by_representatives, `Ends.count_second, `Tables16.total_checks]
  for n in goals do
    unless thms.contains n do throw <| IO.userError s!"Missing theorem: {n}"
  IO.println s!"Replaying {extra.size} safe declarations, including {thms.size} theorem declarations"
  IO.println s!"Excluded implementation-only unsafe or partial declarations: {auxiliaries}"
  let checked ← Environment.replay extra base
  for n in thms do
    unless checked.constants.contains n do throw <| IO.userError s!"Missing after replay: {n}"
  let (_, dep) := ((thms.forM CollectAxioms.collect).run checked).run {}
  for n in dep.visited do
    unless checked.constants.contains n do
      throw <| IO.userError s!"Unknown transitive dependency: {n}"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in dep.axioms do
    unless allowed.contains n do throw <| IO.userError s!"Unexpected dependency: {n}"
  IO.println s!"Axioms used by project theorems: {dep.axioms}"
  IO.println "Kernel replay and dependency audit passed."
