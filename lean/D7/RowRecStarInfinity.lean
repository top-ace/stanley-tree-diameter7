import D7.RowRecStarReflect

/-!
# Local factors at the upper end of the degree variable

Writing Y=1/W leaves the scaled tilt W a and each scaled factor
regular and nonzero at W=0. Both logarithmic shares have limit one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (RatY varY constY offFactor onFactor phi psi varY_ne)

variable {K : Type} [Field K] {z : K}

def capBase (z : K) := (1-varY K*constY z)/(constY z-1)

def capTilt (z : K) := (varY K)⁻¹*capBase z

lemma cap_base (hz : z≠1) : AtValue 0 (capBase z) (z-1)⁻¹ := by
  have h := ((at_one (0:K)).sub ((at_var 0).mul (at_literal _ z))).div
    ((at_literal _ z).sub (at_one _)) (sub_ne_zero.mpr hz)
  simpa only [zero_mul,sub_zero,one_div,capBase] using h

lemma cap_base_ne (hz : z≠1) : capBase z≠0 :=
  (cap_base hz).nonzero (inv_ne_zero (sub_ne_zero.mpr hz))

lemma cap_tilt_ne (hz : z≠1) : capTilt z≠0 :=
  mul_ne_zero (inv_ne_zero (varY_ne _)) (cap_base_ne hz)

lemma cap_rule (hz : z≠1) : (varY K)⁻¹+capTilt z=constY z*(1+capTilt z) := by
  have h := ((at_literal 0 z).sub (at_one _)).nonzero (sub_ne_zero.mpr hz)
  have w := varY_ne K
  unfold capTilt capBase
  field_simp
  ring

lemma cap_off (z : K) (p : ℕ) :
    varY K^(p+1) * offFactor (varY K)⁻¹ (capTilt z) p =
      varY K^(p+1)+capBase z := by
  rw [offFactor,mul_add,mul_one,capTilt,pow_succ,inv_pow]
  have h := varY_ne K
  field_simp

lemma cap_on (K : Type) [Field K] (p : ℕ) :
    varY K^p * onFactor (varY K)⁻¹ p=varY K^p-1 := by
  rw [onFactor,mul_sub,mul_one,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (varY_ne _))]

lemma cap_off_at (hz : z≠1) (p : ℕ) :
    AtValue 0 (varY K^(p+1)*offFactor (varY K)⁻¹ (capTilt z) p) (z-1)⁻¹ := by
  rw [cap_off]
  simpa using ((at_var 0).pow (p+1)).add (cap_base hz)

lemma cap_on_at (K : Type) [Field K] {p : ℕ} (hp : 0<p) :
    AtValue 0 (varY K^p*onFactor (varY K)⁻¹ p) (-1) := by
  rw [cap_on]
  simpa only [zero_pow hp.ne',zero_sub] using ((at_var (0:K)).pow p).sub (at_one _)

lemma cap_regular (hz : z≠1) : D7.Zero.RegularShares (varY K)⁻¹ (capTilt z) := by
  intro p hp
  exact ⟨right_ne_zero_of_mul ((cap_off_at hz p).nonzero (inv_ne_zero (sub_ne_zero.mpr hz))),
    right_ne_zero_of_mul ((cap_on_at K hp).nonzero (neg_ne_zero.mpr one_ne_zero))⟩

lemma cap_phi (hz : z≠1) (p : ℕ) :
    AtValue 0 (phi (varY K)⁻¹ (capTilt z) p) 1 := by
  have e := cap_off z p
  rw [offFactor,mul_add,mul_one] at e
  rw [phi,←mul_div_mul_left _ _ (pow_ne_zero (p+1) (varY_ne K)),add_left_cancel e]
  have nz := inv_ne_zero (sub_ne_zero.mpr hz)
  simpa only [div_self nz] using (cap_base hz).div (cap_off_at hz p) nz

lemma cap_psi (K : Type) [Field K] {p : ℕ} (hp : 0<p) :
    AtValue 0 (psi (varY K)⁻¹ p) 1 := by
  rw [psi,←mul_div_mul_left _ _ (pow_ne_zero p (varY_ne K)),mul_neg,inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (varY_ne _))]
  have nz : -(1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  simpa only [div_self nz] using (at_one 0).neg.div (cap_on_at K hp) nz

end D7.RowRec
