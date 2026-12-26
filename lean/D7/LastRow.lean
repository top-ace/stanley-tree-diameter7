import D7.ReducedRows

/-!
# Removing the last candidate for the exceptional sign

A short row is regular at the origin. For a row of the same size
the only possible pole there is simple, whatever the multiplicity
of the zero of the Wronskian. This forces exponent one.
-/

noncomputable section
open Polynomial Filter
namespace D7.Ratio
open Pole Low

def badRow (r : ℚ → ℚ) (l : ℚ) (m : ℕ) : Prop :=
  ∀ᶠ t : ℚ in atTop, 1-t^m+t^m*(l+t)*r (-t)=0

theorem no_short {p q : Row} (hp : positive p) (hq : positive q) (l : ℚ)
    {m : ℕ} (hm : 0<m) : ¬badRow (short (poly p) (poly q)) l m := by
  intro bad
  let P := poly p
  let Q := poly q
  have e : (1-(-X)^m)*P*Q + (-X)^m*(C l-X)*W P Q=0 := by
    apply eventually_equal
    filter_upwards [regular (monic p).ne_zero,regular (monic q).ne_zero,bad] with t a b h
    change 1-t^m+t^m*(l+t)*short P Q (-t) = 0 at h
    change eval (-t) P ≠ 0 at a
    change eval (-t) Q ≠ 0 at b
    simp only [short,L] at h
    field_simp at h
    simp only [W,eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_one,
      eval_zero,eval_C,eval_X,neg_neg,sub_neg_eq_add]
    linear_combination h
  have hz := congrArg (eval 0) e
  simp [eval_mul,hm.ne',P,Q,regular_zero hp,regular_zero hq] at hz

def atPower (P Q : Poly) (l : ℚ) (m : ℕ) : Prop :=
  2 * (1-(-X)^m) * W P Q * Q + (-X)^m * (C l-X) *
    (derivative (W P Q)*Q - 2 * W P Q * derivative Q)=0

lemma clear_large {P Q : Poly} (hw : W P Q≠0) (hq : Q≠0)
    {l : ℚ} {m : ℕ} (bad : badRow (large P Q) l m) : atPower P Q l m := by
  unfold atPower
  apply eventually_equal
  filter_upwards [regular hw,regular hq,bad] with t a b h
  simp only [large,L] at h
  field_simp at h
  simp only [eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_one,eval_ofNat,
    eval_zero,eval_C,eval_X,neg_neg,sub_neg_eq_add]
  linear_combination h

lemma force_one {P Q : Poly} (hw : W P Q≠0) (hq : eval 0 Q≠0)
    {m : ℕ} (hm : 0<m) {l : ℚ} (h : atPower P Q l m) : m=1 := by
  cases m with
  | zero => omega
  | succ m =>
    by_contra ne
    have hm0 : m≠0 := by omega
    obtain ⟨H,he,ha⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hw 0
    let k := rootMultiplicity 0 (W P Q)
    rw [map_zero,sub_zero] at he ha
    rw [X_dvd_iff,coeff_zero_eq_eval_zero] at ha
    have er : X * derivative (X^k*H) = X^k * (C (k:ℚ)*H + X*derivative H) := by
      simpa using remove_power 0 k H
    have hpow : W P Q=X^k*H := he
    rw [atPower,hpow,pow_succ] at h
    have e : 2*(1-(-X)^m*(-X))*H*Q - (-X)^m*(C l-X)*
        ((C (k:ℚ)*H+X*derivative H)*Q - 2*X*H*derivative Q)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero : (X:Poly)≠0))
      linear_combination h + (-X)^m*(C l-X)*Q*er
    have hz := congrArg (eval 0) e
    simp [eval_mul,hm0,ha,hq] at hz

theorem no_large {p q : Row} (hp : positive p) (hq : positive q)
    (he : p.card=q.card) (hne : p≠q) (l : ℕ) {m : ℕ} (hm : 0<m) :
    ¬ badRow (large (poly p) (poly q)) l m := by
  intro bad
  have hw := wronskian_ne (monic p) (monic q) (distinct.ne hne)
  have h := clear_large hw (monic q).ne_zero bad
  have eq := force_one hw (regular_zero hq) hm h
  rw [eq,atPower,pow_one] at h
  apply incompatible hp hq he hne l
  rw [obstruction]
  linear_combination -h

end D7.Ratio
