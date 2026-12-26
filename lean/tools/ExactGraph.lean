import D7.Reconstruction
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
