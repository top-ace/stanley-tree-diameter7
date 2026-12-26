import D7.Quadratic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Count
import Mathlib.Tactic.Positivity

/-!
# The differential obstruction in the large positive branch test

For a reduced rational function f=P/Q write W=P'Q-PQ'. The identity
for f''/f' is cleared of denominators. No integration or analytic
assumption on the positions of any extra critical points is needed.
-/

noncomputable section
open Polynomial
namespace D7.Pole
open D7.Low

def W (P Q : Poly) := derivative P * Q - P * derivative Q
def obstruction (l : ℚ) (P Q : Poly) : Prop :=
  X * (C l-X) * (derivative (W P Q) * Q - 2 * W P Q * derivative Q) =
    2 * (1+X) * W P Q * Q

lemma origin {l : ℚ} {P Q : Poly} (h : obstruction l P Q)
    (hq : eval 0 Q ≠ 0) : eval 0 (W P Q) = 0 := by
  unfold obstruction at h
  have e := congrArg (eval 0) h
  simp [eval_mul, hq] at e
  exact e

def lead (u : ℚ) (m : ℕ) (P L : Poly) :=
  (X-C u)*W P L - C ((m:ℚ)+1)*P*L

lemma split_W (u : ℚ) (m : ℕ) (P L : Poly) :
    W P ((X-C u)^(m+1)*L) = (X-C u)^m * lead u m P L := by
  unfold W lead
  rw [derivative_mul,derivative_pow_succ,derivative_X_sub_C,pow_succ]
  unfold W
  ring

lemma remove_power (u : ℚ) (k : ℕ) (R : Poly) :
    (X-C u)*derivative ((X-C u)^k * R) =
       (X-C u)^k * (C (k:ℚ)*R + (X-C u)*derivative R) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_mul,derivative_pow_succ,derivative_X_sub_C,pow_succ,Nat.cast_succ]
    ring

lemma reduced_eq {l u : ℚ} {m : ℕ} {P L : Poly}
    (h : obstruction l P ((X-C u)^(m+1)*L)) :
    let H := lead u m P L
    X * (C l-X) * ((C (m:ℚ)*H+(X-C u)*derivative H)*L -
        2*H*(C ((m:ℚ)+1)*L+(X-C u)*derivative L)) =
      2*(1+X)*(X-C u)*H*L := by
  unfold obstruction at h
  rw [split_W] at h
  let Z := X-C u
  have hn := X_sub_C_ne_zero u
  have nz : Z^m * Z^(m+1) ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)
  apply mul_left_cancel₀ nz
  have h₁ := remove_power u m (lead u m P L)
  have h₂ := remove_power u (m+1) L
  rw [Nat.cast_succ] at h₂
  dsimp only [Z]
  linear_combination (X-C u) * h -
    X*(C l-X)*(X-C u)^(m+1)*L * h₁ +
    2*X*(C l-X)*(X-C u)^m*lead u m P L * h₂

/-- A pole of order m+1 has to be at l. The order satisfies u*m=2. -/
theorem pole_order {l u : ℚ} {m : ℕ} {P L : Poly}
    (hu : u ≠ 0) (hp : eval u P ≠ 0) (hl : eval u L ≠ 0)
    (h : obstruction l P ((X-C u)^(m+1)*L)) : u = l ∧ u*(m:ℚ)=2 := by
  have hH : eval u (lead u m P L) ≠ 0 := by
    simp [lead,eval_mul,hp,hl]
    positivity
  have he := reduced_eq h
  dsimp only at he
  have a := congrArg (eval u) he
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_ofNat,eval_one,sub_self] at a
  have h0 : (u-l)*u*((m:ℚ)+2)*eval u (lead u m P L)*eval u L = 0 := by
    linear_combination a
  have e : u=l := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_right hl)).resolve_right hH)).resolve_right
      (by positivity))).resolve_right hu
  refine ⟨e,?_⟩
  subst l
  rw [show C u-X = -(X-C u) by ring, mul_neg, neg_mul] at he
  let H := lead u m P L
  let T := (C (m:ℚ)*H+(X-C u)*derivative H)*L -
        2*H*(C ((m:ℚ)+1)*L+(X-C u)*derivative L)
  have c : -(X*T) = 2*(1+X)*H*L := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero u)
    change -(X*(X-C u)*T) = 2*(1+X)*(X-C u)*H*L at he
    linear_combination he
  have b := congrArg (eval u) c
  dsimp only [T,H] at b
  simp only [eval_neg,eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_ofNat,eval_one,sub_self] at b
  apply mul_right_cancel₀ hl
  apply mul_left_cancel₀ hH
  linear_combination b

end D7.Pole
