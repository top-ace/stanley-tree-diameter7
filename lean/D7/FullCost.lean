import D7.Quadratic
import Mathlib.RingTheory.Coprime.Basic

/-!
# Consequences of the first-difference equation

D and N are a denominator and numerator on the smaller side.
On the other side Z is the cleared moment QJ, j is J(0), and U
is the product of all unused linear factors of Q, with multiplicities.
No assumption that the active sizes on the two sides are disjoint is used.
-/

noncomputable section
open Polynomial
namespace D7.Low

lemma constant_unit {b : ℚ} (hb : b ≠ 0) : IsUnit (C b : Poly) :=
  Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb)

lemma projected_divisibility {D N Q Z U : Poly} {b j : ℚ} (hb : b ≠ 0)
    (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    U ∣ N + C j * D := by
  have h : U ∣ C b * (N + C j * D) := by
    have e : C b * (N + C j * D) = N*Q + D*Z := by
      rw [map_mul] at cross
      linear_combination -cross
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hz _)
  exact (IsUnit.dvd_mul_left (constant_unit hb)).mp h

lemma reduced_divisibility {D N Q Z : Poly} {b j : ℚ} (hc : IsCoprime D N)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    D ∣ Q-C b :=
  hc.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_right _ _)

lemma projected_leading {D N : Poly} (hD : D.Monic)
    (hd : N.natDegree < D.natDegree) (j : ℚ) :
    (N + C j * D).coeff D.natDegree = j := by
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hd, coeff_C_mul, hD.coeff_natDegree, zero_add, mul_one]

lemma projected_nonzero {D N : Poly} (hD : D.Monic) (hn : N ≠ 0)
    (hd : N.natDegree < D.natDegree) (j : ℚ) :
    N + C j * D ≠ 0 := by
  intro h
  have hj := projected_leading hD hd j
  rw [h,coeff_zero] at hj
  rw [←hj,map_zero,zero_mul,add_zero] at h
  exact hn h

lemma projected_degree {D N : Poly} (hd : N.natDegree < D.natDegree) (j : ℚ) :
    (N + C j * D).natDegree ≤ D.natDegree :=
  natDegree_add_le_of_degree_le hd.le (natDegree_C_mul_le _ _)

theorem cost_bound {D N Q Z U : Poly} {b j : ℚ}
    (hD : D.Monic) (hn : N ≠ 0) (hd : N.natDegree < D.natDegree)
    (hb : b ≠ 0) (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) :
    U.natDegree ≤ D.natDegree :=
  (natDegree_le_of_dvd (projected_divisibility hb hu hz cross)
    (projected_nonzero hD hn hd j)).trans (projected_degree hd j)

/-- At full cost the unused polynomial is forced into a one-parameter pencil. -/
theorem full_cost {D N Q Z U : Poly} {b j : ℚ}
    (hD : D.Monic) (hU : U.Monic) (hn : N ≠ 0) (hd : N.natDegree < D.natDegree)
    (hc : IsCoprime D N) (hb : b ≠ 0) (hu : U ∣ Q) (hz : U ∣ Z)
    (cross : N * (Q-C b) = D * (C (b*j)-Z)) (eqd : U.natDegree = D.natDegree) :
    D ∣ Q-C b ∧ j ≠ 0 ∧ U = D + C j⁻¹ * N := by
  refine ⟨reduced_divisibility hc cross, ?_⟩
  have hnz := projected_nonzero hD hn hd j
  have hdeg := projected_degree hd j
  have hlead := projected_leading hD hd j
  obtain ⟨p, e⟩ := projected_divisibility hb hu hz cross
  rw [e] at hnz hdeg hlead
  have hp := right_ne_zero_of_mul hnz
  rw [natDegree_mul hU.ne_zero hp,eqd] at hdeg
  have hp0 := eq_C_of_natDegree_eq_zero (p:=p) (by omega)
  rw [hp0, coeff_mul_C, ← eqd, hU.coeff_natDegree, one_mul] at hlead
  rw [hp0, hlead] at e
  have hj : j ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, add_zero, mul_zero] at e
    exact hn e
  refine ⟨hj, ?_⟩
  have hh : C j⁻¹ * C j = (1:Poly) := by rw [← map_mul, inv_mul_cancel₀ hj, map_one]
  linear_combination -(C j⁻¹) * e + (D-U) * hh

end D7.Low
