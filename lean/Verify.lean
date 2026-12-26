import D7

/-!
# Independent tests of the public theorem

The first example checks the requested type. The second takes only the
two ordinary sums over proper colourings, with no project definition
in its statement. The final command also checks generated declarations.
This file is a consumer of the library and is never imported by it.
-/
open SimpleGraph
open scoped Classical

#print D7.diameter_seven
#print D7.Trunk.OrdinaryCSFEq
#print D7.EqualChromatic
#print D7.chromatic
#print D7.Colours.proper
#print axioms D7.recover_children
#print axioms D7.recover_branches
#print axioms D7.diameter_seven

example {V W : Type} [Fintype V] [Fintype W] :
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), G.IsTree → H.IsTree →
      G.diam = 7 → D7.Trunk.OrdinaryCSFEq G H → Nonempty (G ≃g H) :=
  fun _ _ => D7.diameter_seven

example {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (d : G.diam = 7)
    (e : ∀ n : ℕ,
      (∑ f : V → Fin n,
        if ∀ ⦃i j⦄, G.Adj i j → f i ≠ f j then
          ∏ i, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℤ) else 0) =
      (∑ f : W → Fin n,
        if ∀ ⦃i j⦄, H.Adj i j → f i ≠ f j then
          ∏ i, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℤ) else 0)) :
    Nonempty (G ≃g H) := by
  apply D7.diameter_seven hG hH d
  intro n
  unfold D7.chromatic D7.Colours.proper
  convert e n using 1 <;> apply Finset.sum_congr rfl <;> intro f _ <;>
    split <;> rfl

/- Inspect all imported library declarations, including generated auxiliaries. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut mods : Nat := 0
  let mut used : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`D7).isPrefixOf name && name != `D7 then
      mods := mods + 1
      for info in data.constants do
        count := count + 1
        if let .axiomInfo _ := info then
          throwError "Unexpected local axiom {info.name}"
        for a in (← collectAxioms info.name) do
          unless #[`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "{info.name} depends on {a}"
          used := used.insert a
  logInfo m!"Audited {count} compiled constants from {mods} proof modules. Axioms {used.toArray.qsort Name.lt}."
