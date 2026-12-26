import D7.StatePoint

/-!
# Separating the sampled monomials

The congruence modulo n distinguishes the second coordinates, then
the first coordinates agree by cancellation. No genericity hypothesis
or independent access to the centre types is needed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma powers_gap {r : ℚ} (hr : 1 < r) (m k : ℕ) :
    1 ≤ r^m/r^k ∨ r^m/r^k*r ≤ 1 := by
  have hp := pow_pos (zero_lt_one.trans hr) k
  rcases le_or_gt k m with h|h
  · exact .inl ((one_le_div hp).mpr (pow_le_pow_right₀ hr.le h))
  right
  rw [div_mul_eq_mul_div,←pow_succ,div_le_iff₀ hp,one_mul]
  exact pow_le_pow_right₀ hr.le h

lemma contrast_formula (R : ℚ) (n : ℕ) (p : Kind) (i j : ℕ) :
    contrast (pointX R p) (pointY R n p) (pointZ R n p) i j =
      R^(n*(p.2*i)) / R^(p.2 + (n*p.1-1)*j) := by
  rw [contrast,pointX,pointY,pointZ,div_eq_mul_inv,pow_add,mul_inv_rev,
    inv_pow,←pow_mul,←pow_mul,mul_assoc n]
  ring

lemma point_gap {R : ℚ} (hr : 1 < R) (n : ℕ) (p : Kind) (i j : ℕ) :
    1 ≤ contrast (pointX R p) (pointY R n p) (pointZ R n p) i j ∨
    contrast (pointX R p) (pointY R n p) (pointZ R n p) i j * R ≤ 1 := by
  rw [contrast_formula]
  exact powers_gap hr _ _

lemma exponent_iff {p q : Kind} {n : ℕ}
    (hp : 0 < p.1) (hk : 0 < p.2) (hl : p.2 < n) (hq : q.2 < n) :
    n*(p.2*q.1) = p.2 + (n*p.1-1)*q.2 ↔ q=p := by
  have hn : 1 ≤ n*p.1 := Nat.mul_pos (by omega) hp
  have e : n*p.1*q.2 = (n*p.1-1)*q.2 + q.2 := by
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel hn]
    rw [add_mul,one_mul]
  constructor
  · intro h
    have he : q.2+n*(p.2*q.1) = p.2+n*(p.1*q.2) := by rw [←mul_assoc n p.1]; omega
    have eq := congrArg (· % n) he
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hl] at eq
    rw [eq,mul_comm p.1] at he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he))) eq
  rintro rfl
  rw [mul_comm q.2 q.1,←mul_assoc]
  omega

lemma point_zero_iff {R : ℚ} (hr : 1 < R) {p q : Kind} {n : ℕ}
    (hp : 0 < p.1) (hk : 0 < p.2) (hl : p.2 < n) (hq : q.2 < n) :
    1 + -pointX R p * pointY R n p ^ q.1 * pointZ R n p ^ q.2 = 0 ↔ q=p := by
  rw [neg_mul,neg_mul,←sub_eq_add_neg,sub_eq_zero,eq_comm,←contrast,
    contrast_formula,div_eq_one_iff_eq (pow_pos (zero_lt_one.trans hr) _).ne',
    (pow_right_strictMono₀ hr).injective.eq_iff,exponent_iff hp hk hl hq]

end D7.State

