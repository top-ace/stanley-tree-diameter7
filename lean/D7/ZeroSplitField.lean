import D7.ZeroMarkWeight

/-!
# Rational functions for separating the side aggregates

Use an independent variable Y over any coefficient field containing z.
For a = (Y−z)/(z−1), the numerator and denominator used for Hₚ have
degrees p+1 and 2p+1. Their low terms start at orders p and zero.
This permits a direct proof of independence without roots of unity.
-/

noncomputable section
open Polynomial
namespace D7.Zero

abbrev RatY (F : Type) [Field F] := FractionRing (Polynomial F)

variable {F : Type} [Field F]

def embedY (F : Type) [Field F] : Polynomial F →+* RatY F := algebraMap _ _
def varY (F : Type) [Field F] : RatY F := embedY F X
def constY (z : F) : RatY F := embedY F (C z)
def tiltPoly (z : F) : Polynomial F := (X-C z)*C (z-1)⁻¹
def tilt (z : F) : RatY F := embedY F (tiltPoly z)

lemma embedY_inj (F : Type) [Field F] : Function.Injective (embedY F) :=
  IsFractionRing.injective _ _

lemma embedY_ne {p : Polynomial F} (hp : p ≠ 0) : embedY F p ≠ 0 := by
  rw [← map_zero (embedY F)]
  exact (embedY_inj F).ne hp

lemma varY_ne (F : Type) [Field F] : varY F ≠ 0 := embedY_ne X_ne_zero

lemma varY_ne_one (F : Type) [Field F] : varY F ≠ 1 := by
  rw [varY,← map_one (embedY F)]
  apply (embedY_inj F).ne
  intro h
  simpa using congrArg natDegree h

variable {z : F}

lemma tilt_condition (hz : z ≠ 1) :
    varY F + tilt z = constY z * (1+tilt z) := by
  have e : (C z - 1) * tiltPoly z = X-C z := by
    rw [tiltPoly,mul_left_comm,← map_one (C : F →+* Polynomial F),
      ← map_sub,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hz),map_one,mul_one]
  rw [varY,tilt,constY,← map_add,← map_one (embedY F),← map_add,← map_mul]
  apply congrArg (embedY F)
  linear_combination -e

lemma tilt_degree (hz : z ≠ 1) : (tiltPoly z).natDegree = 1 := by
  rw [tiltPoly,natDegree_mul_C (inv_ne_zero (sub_ne_zero.mpr hz)),natDegree_X_sub_C]

lemma tilt_ne (hz : z ≠ 1) : tiltPoly z ≠ 0 := by
  intro h
  have e := tilt_degree hz
  rw [h,natDegree_zero] at e
  contradiction

lemma tilt_constant (hz : z ≠ 1) : 1 + eval 0 (tiltPoly z) ≠ 0 := by
  simp only [tiltPoly,eval_mul,eval_sub,eval_X,eval_C,zero_sub]
  have h : z-1 ≠ 0 := sub_ne_zero.mpr hz
  have e : 1 + -z * (z-1)⁻¹ = -(z-1)⁻¹ := by
    field_simp
    ring
  rw [e]
  exact neg_ne_zero.mpr (inv_ne_zero h)

def offPoly (z : F) (p : ℕ) : Polynomial F := 1 + tiltPoly z * X^p
def onPoly (F : Type) [Field F] (p : ℕ) : Polynomial F := 1-X^p
def gapDen (z : F) (p : ℕ) := onPoly F p * offPoly z p
def gapNum (z : F) (p : ℕ) := (1+tiltPoly z)*X^p

lemma off_const (z : F) {p : ℕ} (hp : 0 < p) : eval 0 (offPoly z p) = 1 := by
  simp [offPoly,eval_mul,eval_pow,zero_pow hp.ne']

lemma on_const (F : Type) [Field F] {p : ℕ} (hp : 0 < p) :
    eval 0 (onPoly F p) = 1 := by
  simp [onPoly,eval_pow,zero_pow hp.ne']

lemma off_ne (z : F) {p : ℕ} (hp : 0 < p) : offPoly z p ≠ 0 := by
  intro h
  have e := off_const z hp
  rw [h,eval_zero] at e
  exact zero_ne_one e

lemma on_ne (F : Type) [Field F] {p : ℕ} (hp : 0 < p) : onPoly F p ≠ 0 := by
  intro h
  have e := on_const F hp
  rw [h,eval_zero] at e
  exact zero_ne_one e

lemma den_const (z : F) {p : ℕ} (hp : 0 < p) : eval 0 (gapDen z p) = 1 := by
  rw [gapDen, eval_mul,off_const z hp,on_const F hp,one_mul]

lemma den_ne (z : F) {p : ℕ} (hp : 0 < p) : gapDen z p ≠ 0 :=
  mul_ne_zero (on_ne F hp) (off_ne z hp)

lemma off_deg (hz : z ≠ 1) (p : ℕ) : (offPoly z p).natDegree = 1+p := by
  have e : (tiltPoly z * X^p).natDegree = 1+p := by
    rw [natDegree_mul (tilt_ne hz) (pow_ne_zero _ X_ne_zero),tilt_degree hz,natDegree_X_pow]
  rw [offPoly,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,e]; omega),e]

lemma on_deg {p : ℕ} (hp : 0 < p) : (onPoly F p).natDegree = p := by
  rw [onPoly,natDegree_sub_eq_right_of_natDegree_lt
    (by rw [natDegree_one,natDegree_X_pow]; exact hp),natDegree_X_pow]

lemma den_deg (hz : z ≠ 1) {p : ℕ} (hp : 0 < p) :
    (gapDen z p).natDegree = p+(1+p) := by
  rw [gapDen,natDegree_mul (on_ne F hp) (off_ne z hp),on_deg hp,off_deg hz]

lemma off_embed (z : F) (p : ℕ) : offFactor (varY F) (tilt z) p = embedY F (offPoly z p) := by
  simp only [offFactor,varY,tilt,offPoly,map_add,map_one,map_mul,map_pow]

lemma on_embed (F : Type) [Field F] (p : ℕ) : onFactor (varY F) p = embedY F (onPoly F p) := by
  simp only [onFactor,varY,onPoly,map_sub,map_one,map_pow]

lemma formal_shares (z : F) : RegularShares (varY F) (tilt z) := by
  intro p hp
  rw [off_embed,on_embed]
  exact ⟨embedY_ne (off_ne z hp),embedY_ne (on_ne F hp)⟩

lemma gap_quotient (z : F) {p : ℕ} (hp : 0 < p) :
    gap (varY F) (tilt z) p = embedY F (gapNum z p) / embedY F (gapDen z p) := by
  obtain ⟨a,b⟩ := formal_shares z p hp
  rw [gap_formula _ _ p a b]
  simp only [gapNum,gapDen,onPoly,offPoly,varY,tilt,map_add,map_one,map_mul,map_pow,map_sub]

end D7.Zero
