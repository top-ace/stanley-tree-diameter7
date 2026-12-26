import D7.Transverse

/-!
# Normalized highest homogeneous parts

The table is written with s = -t. A positive size-one label is l.
Exponents m,n are the positive numbers of zero children on the
designated sides. Interchanging the sides interchanges these inputs.
In the penultimate case the index k+2 is the total number of size-one
rows less one. In the last positive case r is the number of rows of
size at least two on the other side, less one.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.Moments
open Ratio Low

inductive Form (I : Type) where
  | plain
  | moment (k : ℕ)
  | oneShort (A : I → Bool)
  | pair (k j : ℕ)
  | penultimate (k : ℕ) (B : I → Bool)
  | lastPositive (r : ℕ) (B : I → Bool)
  | lastException

variable {I : Type} (m n l : ℕ) (t : ℚ) (Z : ℕ → Poly)

def free : Form I → Poly
  | .plain => 1
  | .moment k => Z (k+2)
  | .oneShort _ => 1
  | .pair k j => Z (k+2)*Z (j+2)
  | .penultimate k _ => Z (k+2)+C (t^(n-1)*(l+t))*Z (k+3)
  | .lastPositive r _ => C (1+t^n*r)
  | .lastException => C (1-t^n)

def multiplier : Form I → I → Poly
  | .plain, _ => 0
  | .moment _, _ => 0
  | .oneShort A, i => if A i then C (t^m*(l+t)) else 0
  | .pair _ _, _ => 0
  | .penultimate k B, i => if B i then C (t^(n-1)*(l+t))*Z (k+2) else 0
  | .lastPositive r B, i =>
      if B i then C ((l+t)*t^(m+n-1)) else C ((l+t)*(t^m+t^(m+n-1)*(r+1)))
  | .lastException, _ => C (t^m*(l+t))

lemma free_pos {F : Form I} (he : F≠.lastException)
    (ht : 0<t) (hz : ∀ i, 2 ≤ i → 0<eval 0 (Z i)) :
    0 < eval 0 (free n l t Z F) := by
  cases F with
  | plain => simp [free]
  | moment k => exact hz _ (by omega)
  | oneShort => simp [free]
  | pair k j =>
    rw [free,eval_mul]
    exact mul_pos (hz _ (by omega)) (hz _ (by omega))
  | penultimate k =>
    rw [free,eval_add,eval_mul,eval_C]
    exact add_pos (hz _ (by omega)) (mul_pos (by positivity) (hz _ (by omega)))
  | lastPositive r =>
    rw [free,eval_C]
    positivity
  | lastException => contradiction

lemma multiplier_nonneg (F : Form I) (ht : 0<t) (hz : ∀ i, 2 ≤ i → 0<eval 0 (Z i)) (i : I) :
    0 ≤ eval 0 (multiplier m n l t Z F i) := by
  cases F with
  | plain | moment | pair => simp [multiplier]
  | oneShort A =>
    rw [multiplier]
    split
    · rw [eval_C]; positivity
    · simp
  | penultimate k B =>
    rw [multiplier]
    split
    · rw [eval_mul,eval_C]
      exact mul_nonneg (by positivity) (hz _ (by omega)).le
    · simp
  | lastPositive r B =>
    rw [multiplier]
    split <;> rw [eval_C] <;> positivity
  | lastException => rw [multiplier,eval_C]; positivity

variable (F : Form I) (p : I → Row)

def correction (i : I) :=
  multiplier m n l t Z F i * Vline (p i) (-t) Z

def part (S : Finset I) :=
  D7.Order.top S (fun i => Uline (p i) (-t) Z) (correction m n l t Z F p) (free n l t Z F)

theorem bracket_ne {S : Finset I} {q : Row} {M : ℕ → ℚ} (ht : 0<t)
    (hm : ∀ k, 0 < M k) (hg : ∀ i ∈ S, 0 < R (p i) (-t) M)
    (hx : 1-t^n+t^m*((l:ℚ)+t)*∑ i ∈ S, R (p i) (-t) M ≠ 0) :
    D7.Order.bracket S (fun i => Uline (p i) (-t) (line q (-t) M))
      (correction m n l t (line q (-t) M) F p) (free n l t (line q (-t) M) F) ≠ 0 := by
  have hz (k : ℕ) (hk : 2≤k) : 0<eval 0 (line q (-t) M k) := by
    rw [at_origin q (-t) M hk]
    exact hm k
  simp only [D7.Order.bracket,correction,eval_mul,origin_V,origin_U,mul_div_assoc]
  by_cases he : F=.lastException
  · subst F
    simp only [free,multiplier,eval_C,←Finset.mul_sum]
    exact hx
  apply ne_of_gt
  apply add_pos_of_pos_of_nonneg (free_pos n l t _ he ht hz)
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (multiplier_nonneg m n l t _ F ht hz i) (hg i hi).le

end D7.Moments
