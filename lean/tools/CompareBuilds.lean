import Lean.Environment

/-!
Compare the declarations in two local builds. Lake adds its package
identifier to the module data, so compare ConstantInfo by name instead
of comparing serialized files.
-/
open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw <| IO.userError "Supply one or more D7 module names."
  let mut total : Nat := 0
  let mut different : Nat := 0
  for stem in args do
    unless stem.toList.all (fun c => c.isAlphanum || c == '_') do
      throw <| IO.userError "Invalid stem"
    let (a, _) ← readModuleData s!"lib/D7/{stem}.olean"
    let (b, _) ← readModuleData s!".lake/build/lib/lean/D7/{stem}.olean"
    unless a.constants.size == b.constants.size do
      throw <| IO.userError s!"Different numbers of constants in {stem}"
    let mut lookup : NameMap ConstantInfo := {}
    for ci in b.constants do
      lookup := lookup.insert ci.name ci
    for ci in a.constants do
      total := total + 1
      match lookup.find? ci.name with
      | none => throw <| IO.userError s!"Missing {ci.name} in Lake build"
      | some cj =>
        if ci != cj then
          different := different + 1
          IO.println s!"Difference in {stem} {ci.name} type={ci.type == cj.type} body={ci.value? true == cj.value? true}"
  IO.println s!"Compared {total} local declarations in {args.length} modules. Mismatches {different}."
  if different != 0 then
    throw <| IO.userError "Builds differ."
