import D7.Quadratic
import Mathlib.Algebra.Polynomial.Taylor

/-!
# The reversed polynomial for two equally repeated sizes

Work over any field of characteristic zero, so the parameter z is
allowed to be a rational function in the direction variables.
-/

noncomputable section
open Polynomial
namespace D7.Reversed
variable {K : Type*} [Field K]

def line (x : K) := 1 + X * C x

lemma binom (x : K) (n k : ℕ) :
    ((line x)^n).coeff k = (n.choose k : K)*x^k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, line, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_C]
    cases k with
    | zero =>
      rw [coeff_mul_X_zero,zero_mul,add_zero]
      exact (ih 0).trans (by simp)
    | succ k =>
      rw [coeff_mul_X]
      change (line x ^ n).coeff (k+1)+(line x ^ n).coeff k*x = _
      rw [ih,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring

lemma choose_three [CharZero K] (n : ℕ) :
    (n.choose 3 : K) = (n:K)*(n-1)*(n-2)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.choose_succ_succ n 2,Nat.cast_add,Nat.cast_choose_two,Nat.cast_succ,ih]
    ring

def U (x y z : K) (l : ℕ) :=
  line x * line y^l + C z * line y * line x^l - C (x*y^l+z*y*x^l)*X^(l+1)
def V (x y z : K) (l : ℕ) :=
  C z * line y^l - line x^l - C (z*y^l-x^l)*X^l
def rem (x y z : K) (l : ℕ) :=
  U x y z l * V x y z l -
    C (z^2-1)*(line x^l*line y^l - C ((x*y)^l)*X^(2*l))

def bare (x y z : K) (l : ℕ) :=
  C z * (line x * line y^(2*l) - line y * line x^(2*l)) +
  X * (C (y*z^2-x) * (line x^l * line y^l))

lemma trimmed (x y z : K) (l : ℕ) :
    rem x y z l = bare x y z l -
      X^l * (C (z*y^l-x^l) * (line x * line y^l + C z * line y * line x^l))
      + X^(l+1) * (-C (x*y^l+z*y*x^l) * V x y z l)
      + X^(2*l) * (C (z^2-1) * C ((x*y)^l)) := by
  unfold rem U V bare
  rw [Nat.mul_comm 2 l]
  simp [line, pow_mul]
  ring

lemma low (x y z : K) {l i : ℕ} (hi : i<l) :
    (rem x y z l).coeff i = (bare x y z l).coeff i := by
  rw [trimmed]
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul', ite_eq_right (by omega : ¬ l ≤ i),
    ite_eq_right (by omega : ¬ l+1 ≤ i), ite_eq_right (by omega : ¬ 2*l ≤ i),add_zero,sub_zero]

lemma boundary (x y z : K) {l : ℕ} (hl : 0<l) :
    (rem x y z l).coeff l =
      (bare x y z l).coeff l - (z*y^l-x^l)*(1+z) := by
  rw [trimmed]
  simp only [coeff_add,coeff_sub,coeff_X_pow_mul', ite_eq_left (Nat.le_refl l),
    ite_eq_right (by omega : ¬ l+1 ≤ l), ite_eq_right (by omega : ¬ 2*l ≤ l),Nat.sub_self,
    add_zero,coeff_C_mul]
  simp [coeff_zero_eq_eval_zero,line]

lemma line_step (x : K) (p : K[X]) (k : ℕ) :
    (line x * p).coeff (k+1) = p.coeff (k+1) + x * p.coeff k := by
  rw [line,add_mul,one_mul, mul_assoc,coeff_add,coeff_X_mul,coeff_C_mul]

lemma read_bare (x y z : K) (l k : ℕ) :
    (bare x y z l).coeff (k+1) =
      z * (((2*l).choose (k+1) : K) * (y^(k+1)-x^(k+1)) +
           ((2*l).choose k : K) * (x*y^k-y*x^k)) +
      (y*z^2-x)*(line x^l*line y^l).coeff k := by
  rw [bare,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,coeff_sub,line_step,line_step]
  simp only [binom]
  ring

lemma middle_one (x y : K) (l : ℕ) :
    (line x^l * line y^l).coeff 1 = l*x+l*y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (line x^l).coeff i*(line y^l).coeff j)]
  norm_num [Finset.sum_range_succ,binom]
  ring

lemma middle_two [CharZero K] (x y : K) (l : ℕ) :
    (line x^l * line y^l).coeff 2 =
      (l:K)*(l-1)/2*(x^2+y^2) + (l:K)^2*x*y := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (line x^l).coeff i*(line y^l).coeff j)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [binom,Nat.cast_choose_two]
  ring

end D7.Reversed
