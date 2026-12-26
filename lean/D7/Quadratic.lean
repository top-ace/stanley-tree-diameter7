import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The quadratic denominators in the low-order exclusion

The variables are the sizes divided by the distinguished size. The
hypotheses are the divisibility and linear pencil forced by the
multiplicity argument. The entries of a row are counted with multiplicity.
-/

noncomputable section
open Polynomial
namespace D7.Low

abbrev Poly := ℚ[X]

def lin (x : ℚ) : Poly := X + C x
def quad (a b : ℚ) : Poly := C a + X * (C b + X)
def cubic (a b c : ℚ) : Poly := C a + X * (C b + X * (C c + X))
def quart (a b c d : ℚ) : Poly :=
  C a + X * (C b + X * (C c + X * (C d + X)))

lemma quad_deg (a b : ℚ) : (quad a b).natDegree = 2 := by
  unfold quad
  compute_degree!

lemma equal_quad {a b c d : ℚ} (h : quad a b = quad c d) : a=c ∧ b=d := by
  constructor
  · simpa [quad] using congrArg (fun f : Poly => f.coeff 0) h
  · simpa [quad] using congrArg (fun f : Poly => f.coeff 1) h

lemma no_linear_remainder {a b r s : ℚ} (h : quad a b ∣ C r + X * C s) :
    r=0 ∧ s=0 := by
  have hz := eq_zero_of_dvd_of_natDegree_lt h (by rw [quad_deg]; compute_degree!)
  constructor
  · simpa using congrArg (fun f : Poly => f.coeff 0) hz
  · simpa using congrArg (fun f : Poly => f.coeff 1) hz

lemma no_constant {D : Poly} (hD : 0 < D.natDegree) {a : ℚ} (h : D ∣ C a) :
    a = 0 :=
  C_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt h (by rwa [natDegree_C]))

lemma residue_power {D U N Q V : Poly} {b c : ℚ} (k : ℕ)
    (hQ : D ∣ Q - C b) (hp : U = D + C c * N) (hq : Q * V = U^k) :
    D ∣ C c^k * N^k - C b * V := by
  have hd : D ∣ U - C c*N := by rw [hp, add_sub_cancel_right]
  have H := dvd_sub (dvd_mul_of_dvd_left hQ V)
    (dvd_trans hd (sub_dvd_pow_sub_pow U (C c*N) k))
  rw [sub_mul, hq, mul_pow] at H
  convert H using 1
  ring

/-- Profile 1,1,1 against x,x,x. -/
theorem equal_triples (x : ℚ) (h : quad 3 3 ∣ lin x ^ 3 - C (x^3)) : x=1 := by
  have e : lin x^3 - C (x^3) =
      quad 3 3 * (X+C (3*x-3)) + (C (9-9*x) + X*C (3*x^2-9*x+6)) := by
    simp [quad,lin,map_ofNat]
    ring
  rw [e, dvd_add_right (dvd_mul_right _ _)] at h
  linarith [(no_linear_remainder h).1]

/-- Profile 1,1,1 against x,x,x,t. -/
theorem triple_and_spare (x t c : ℚ) (hc : c ≠ 0)
    (hp : lin x * lin t = quad 3 3 + C c)
    (hQ : quad 3 3 ∣ lin x^3 * lin t - C (x^3*t)) : False := by
  have e : quad (x*t) (x+t) = quad (3+c) 3 := by
    rw [show quad (x*t) (x+t) = lin x * lin t by simp [quad,lin]; ring, hp]
    simp [quad,map_ofNat]
    ring
  obtain ⟨e0,e1⟩ := equal_quad e
  have r : lin x^3 * lin t - C (x^3*t) =
      quad 3 3 * (lin x^2+C c) +
      (C (c*(x^2-3)-x^3*t)+X*C (c*(2*x-3))) := by
    rw [show lin x^3 * lin t = (lin x * lin t)*lin x^2 by ring, hp]
    simp [quad,lin,map_ofNat]
    ring
  rw [r, dvd_add_right (dvd_mul_right _ _)] at hQ
  obtain ⟨h0,h1⟩ := no_linear_remainder hQ
  have hx : x=3/2 := by linarith [(mul_eq_zero.mp h1).resolve_left hc]
  have ht : t=3/2 := by linarith
  rw [hx,ht] at e0 h0
  linarith

/-- Opposite nonzero differences at the distinguished size.
This also includes t=1. -/
theorem cancelled_pair (t c b : ℚ) (ht : 0 < t) (hc : c ≠ 0) (U : Poly)
    (hp : U = quad (1+2*t) (2+t) + C c)
    (hQ : quad (1+2*t) (2+t) ∣ U^3 * lin 1^2 - C b) : False := by
  let D := quad (1+2*t) (2+t)
  have hmod : D ∣ U^3 - C c^3 := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow U (C c) 3)
    rw [hp, add_sub_cancel_right]
  have H := dvd_sub hQ (dvd_mul_of_dvd_left hmod (lin 1^2))
  have e : U^3 * lin 1^2 - C b - (U^3-C c^3)*lin 1^2 =
      D * C c^3 + (C (-2*t*c^3-b) + X * C (-t*c^3)) := by
    simp [D,quad,lin,map_ofNat]
    ring
  rw [e, dvd_add_right (dvd_mul_right _ _)] at H
  exact (mul_ne_zero (neg_ne_zero.mpr ht.ne') (pow_ne_zero 3 hc)) (no_linear_remainder H).2

/-- The common factor for four identical positions reduces the denominator to degree two. -/
theorem four_uniform (U : Poly) (c : ℚ) (hp : U = quad 2 2 + C c)
    (hQ : quad 2 2 ∣ U^3 - C ((2+c)^3)) : False := by
  have hd : quad 2 2 ∣ U-C c := by rw [hp, add_sub_cancel_right]
  have H := dvd_sub hQ (dvd_trans hd (sub_dvd_pow_sub_pow U (C c) 3))
  rw [show U^3-C ((2+c)^3)-(U^3-C c^3) = C (c^3-(2+c)^3) by simp] at H
  have h := sub_eq_zero.mp (no_constant (by rw [quad_deg]; decide) H)
  have he : c=2+c := Odd.pow_injective (by decide : Odd 3) h
  linarith

end D7.Low
