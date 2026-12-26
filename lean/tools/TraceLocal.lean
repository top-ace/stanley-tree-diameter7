import D7

/-!
Read the names in the actual types and proof or definition bodies.
Limit the output to references between D7 declarations. This file
consumes the built library and is not part of the proof.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut owned : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`D7).isPrefixOf mod then
      for ci in data.constants do
        owned := owned.insert ci.name
  let refs := fun (e : Expr) =>
    let names := (e.getUsedConstants.filter (fun n => owned.contains n)).qsort Name.lt
    String.intercalate "|" (names.toList.map fun n => toString n)
  -- Equation theorems can be generated independently by multiple modules.
  -- Use the unique declaration and owner selected in the loaded environment.
  for n in owned.toArray.qsort Name.lt do
    let some ci := env.find? n | throwError "Missing {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner for {n}"
    let mod := env.header.moduleNames[idx]!
    let kind := if ci.isTheorem then "thm" else "other"
    let body := match ci.value? (allowOpaque := true) with
      | some e => refs e
      | none => ""
    IO.println s!"{mod}\t{ci.name}\t{kind}\t{refs ci.type}\t{body}"
