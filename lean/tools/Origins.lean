import D7
open Lean

run_cmd do
  let env ← getEnv
  let mut seen : NameMap Name := {}
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`D7).isPrefixOf mod then
      for ci in data.constants do
        if let some first := seen.find? ci.name then
          let some idx := env.getModuleIdxFor? ci.name | throwError "Missing {ci.name}"
          let some loaded := env.find? ci.name | throwError "Missing type {ci.name}"
          unless ci.isTheorem && loaded.type == ci.type do
            throwError "Unexpected duplicate {ci.name}"
          IO.println s!"{ci.name}\t{first}\t{mod}\t{env.header.moduleNames[idx]!}"
          count := count + 1
        else
          seen := seen.insert ci.name mod
  IO.println s!"{count} repeated theorem entries."
