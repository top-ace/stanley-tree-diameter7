import D7.ZeroBareSoloTest

/-!
# The two equations on the singleton row

The switch τ is one exactly for a one-terminal row. In the quadratic
equation it multiplies that row's second elementary coefficient, which
is zero in either case.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

lemma key_base (q : ℕ) (A z : ℚ) :
    (residualKey q A z).coeff 0 = A - signedPower q z := by
  simp [residualKey,coeff_one_add_X_pow]

lemma key_slope (q : ℕ) (A z : ℚ) : (residualKey q A z).coeff 1 = q*A := by
  simp [residualKey,coeff_one_add_X_pow,mul_comm]

lemma series_base (z : ℚ) (c : Row) : (terminalSeries 1 z c).coeff 0 = 1 := by
  simpa using (terminals_two (one_ne_zero : (1:ℚ) ≠ 0) z c).base

lemma series_linear (z : ℚ) (c : Row) : (terminalSeries 1 z c).coeff 1 = labelSum z c := by
  simpa using (terminals_two (one_ne_zero : (1:ℚ) ≠ 0) z c).slope

lemma switch_zero {p : ℕ} (h : 2 ≤ p) : shortSwitch p=0 :=
  zero_pow (by omega)

lemma series_quad (z : ℚ) {c : Row} (hc : 0 < c.card) :
    shortSwitch c.card * (terminalSeries 1 z c).coeff 2 = 0 := by
  by_cases h : 2 ≤ c.card
  · rw [switch_zero h,zero_mul]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show c.card=1 by omega)
  rw [terminalSeries,Multiset.map_singleton,Multiset.prod_singleton,coeff_add,
    coeff_X_mul _ 1,coeff_C,coeff_C]
  simp

lemma probe_linear (q : ℕ) (A z H τ I : ℚ) (c : Row) :
    (singletonProbe q A z H τ I c).coeff 1 =
      τ*(A-signedPower q z)*labelSum z c +
        (τ*(q*A)+H*(A-signedPower q z)+H*signedPower q z*I) := by
  rw [singletonProbe,one_product_coeff,series_base,series_linear,coeff_add,coeff_add,
    zero_product_coeff,one_product_coeff,key_base,key_slope]
  simp

lemma probe_quadratic (q : ℕ) (A z H τ I : ℚ) (c : Row)
    (hc : τ*(terminalSeries 1 z c).coeff 2 = 0) :
    (singletonProbe q A z H τ I c).coeff 2 =
      (τ*(q*A)+H*(A-signedPower q z)+H*signedPower q z*I)*labelSum z c +
        (τ*(residualKey q A z).coeff 2+H*(q*A)) := by
  rw [singletonProbe,two_product_coeff,series_base,series_linear,
    coeff_add,coeff_add,coeff_add,zero_product_coeff,one_product_coeff,two_product_coeff,
    key_base,key_slope]
  simp
  rcases mul_eq_zero.mp hc with h|h
  · exact .inl (.inl h)
  exact .inr h

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.first_probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let τ := shortSwitch j.2.card
    let H := z^j.1
    let r := signedPower q z
    τ*(A-r)*(labelSum z j.2-labelSum z k.2)+H*r*(emptySwitch t-emptySwitch v)=0 := by
  have e := (m.probe hz).slope
  rw [probe_linear,probe_linear] at e
  dsimp only
  linear_combination e

lemma StarSolo.second_probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let τ := shortSwitch j.2.card
    let H := z^j.1
    let r := signedPower q z
    (τ*(q*A)+H*(A-r)+H*r*emptySwitch t)*labelSum z j.2 =
      (τ*(q*A)+H*(A-r)+H*r*emptySwitch v)*labelSum z k.2 := by
  have e := (m.probe hz).quad
  rw [probe_quadratic _ _ _ _ _ _ _ (series_quad z m.size),
    probe_quadratic _ _ _ _ _ _ _ (by rw [m.sizes];exact series_quad z m.swap.size)] at e
  exact add_right_cancel e

end D7.Zero
