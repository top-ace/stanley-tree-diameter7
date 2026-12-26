import D7.CoreCompare
import D7.Weighted

/-!
# Shift tests used in the equal reciprocal-sum comparison

The ordinary test is needed only for the zeroth layer of the positive
branches. The marked test permits that layer as well.
-/

noncomputable section
namespace D7.RowRec

def CommonLaw : Prop :=
  ∀ {j : ℕ} {A B : Deck.Bag}, Pole.Layer j A → Pole.Layer j B → A ≠ B →
    ∀ {t : ℚ}, t ≠ 1 → ∀ {s : Finset ℕ}, s.Nonempty → (∀ d ∈ s, 0 < d) →
      ∀ (f : ℕ → SeriesOps.MP) (r : ℕ → ℕ), Set.InjOn r (s:Set ℕ) →
        (∀ d ∈ s, f d ≠ 0 ∧ SeriesOps.Invariant (f d) ∧ (f d).IsHomogeneous (r d)) →
          ∑ d ∈ s, MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (OrderDual.ofDual i)) (f d) *
            (Seat.responseAt A B d - t • (Pole.y d * Pole.b 1 * Seat.responseAt A B 1)) ≠ 0

def PlainLaw : Prop :=
  ∀ {s : Finset ℕ}, s.Nonempty → (∀ d ∈ s, 0 < d) →
    ∀ (f : ℕ → SeriesOps.MP) (r : ℕ → ℕ), Set.InjOn r (s:Set ℕ) →
      (∀ d ∈ s, f d ≠ 0 ∧ SeriesOps.Invariant (f d) ∧ (f d).IsHomogeneous (r d)) →
        ∑ d ∈ s, MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (OrderDual.ofDual i)) (f d) *
          Pole.y d ≠ 0

end D7.RowRec
