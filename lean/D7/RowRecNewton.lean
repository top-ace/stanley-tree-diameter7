import D7.RowRec
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative

/-!
# First changing elementary coefficient

We truncate the logarithmic derivative by finite geometric identities.
No analytic expansion or choice of a logarithm is involved. Multiplication
by k is kept in the statements, which fixes the sign and normalization.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def moment (L : Multiset ℚ) (k : ℕ) : ℚ := (L.map fun a => a^k).sum

def elementary (L : Multiset ℚ) : Poly := (L.map fun a => 1+C a*X).prod

def logarithmic (L : Multiset ℚ) (n : ℕ) : Poly :=
  ∑ i ∈ Finset.range n, C ((-1)^i * moment L (i+1)) * X^i

lemma moment_cons (a : ℚ) (L : Multiset ℚ) (j : ℕ) :
    moment (a ::ₘ L) j = a^j + moment L j := by simp [moment]

lemma elementary_cons (a : ℚ) (L : Multiset ℚ) :
    elementary (a ::ₘ L) = (1+C a*X)*elementary L := by simp [elementary]

lemma elementary_zero (L : Multiset ℚ) : (elementary L).coeff 0 = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary]
  | cons a L ih =>
    rw [elementary_cons,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,ih]
    simp

lemma elementary_bound (L : Multiset ℚ) : (elementary L).natDegree ≤ L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary]
  | cons a L ih =>
    rw [elementary_cons,Multiset.card_cons]
    have h : (1+C a*X).natDegree ≤ 1 := by compute_degree!
    exact natDegree_mul_le.trans (by omega)

lemma log_cons (a : ℚ) (L : Multiset ℚ) (n : ℕ) :
    logarithmic (a ::ₘ L) n = logarithmic {a} n + logarithmic L n := by
  unfold logarithmic
  simp [moment,mul_add,add_mul,Finset.sum_add_distrib]

lemma log_single (a : ℚ) (n : ℕ) :
    (1+C a*X)*logarithmic {a} n = C a - X^n*C ((-1)^n*a^(n+1)) := by
  induction n with
  | zero => simp [logarithmic]
  | succ n ih =>
    rw [logarithmic,Finset.sum_range_succ,←logarithmic,mul_add,ih]
    simp [moment,pow_succ]
    ring

lemma log_derivative (L : Multiset ℚ) (n : ℕ) :
    X^n ∣ derivative (elementary L) - elementary L * logarithmic L n := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary,logarithmic,moment]
  | cons a L ih =>
    obtain ⟨P,hP⟩ := ih
    refine ⟨(1+C a*X)*P + C ((-1)^n*a^(n+1))*elementary L,?_⟩
    rw [elementary_cons,derivative_mul,log_cons]
    simp only [map_add,derivative_one,derivative_C,derivative_mul,derivative_X,zero_mul,
      mul_one,zero_add]
    linear_combination (1+C a*X)*hP - elementary L * log_single a n

lemma newton (L : Multiset ℚ) (n : ℕ) :
    (elementary L).coeff (n+1) * ((n:ℚ)+1) =
      ∑ i ∈ Finset.range (n+1), (-1:ℚ)^i * moment L (i+1) * (elementary L).coeff (n-i) := by
  have h := X_pow_dvd_iff.mp (log_derivative L (n+1)) n (by omega)
  rw [coeff_sub,sub_eq_zero,coeff_derivative,logarithmic,mul_comm (elementary L),Finset.sum_mul,
    finsetSum_coeff] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

lemma newton_low {L M : Multiset ℚ} {k : ℕ}
    (low : ∀ j, 0<j → j<k → moment L j = moment M j) :
    ∀ i, i<k → (elementary L).coeff i = (elementary M).coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => rw [elementary_zero,elementary_zero]
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
      rw [newton,newton]
      apply Finset.sum_congr rfl
      intro j hj
      have lt := Finset.mem_range.mp hj
      rw [low (j+1) (by omega) (by omega),ih (n-j) (by omega) (by omega)]

theorem newton_first {L M : Multiset ℚ} {k : ℕ} (hk : 0<k)
    (low : ∀ j, 0<j → j<k → moment L j = moment M j) :
    (k:ℚ)*((elementary L).coeff k - (elementary M).coeff k) =
      (-1:ℚ)^(k-1) * (moment L k - moment M k) := by
  obtain _|n := k
  · omega
  rw [mul_sub,mul_comm (↑(n+1):ℚ),mul_comm (↑(n+1):ℚ),Nat.cast_succ,newton,newton,
    ←Finset.sum_sub_distrib,Finset.sum_range_succ]
  rw [Finset.sum_eq_zero (s:=Finset.range n)]
  · rw [Nat.sub_self,elementary_zero,elementary_zero,Nat.add_sub_cancel]
    ring
  · intro i hi
    have lt := Finset.mem_range.mp hi
    rw [low (i+1) (by omega) (by omega),newton_low low (n-i) (by omega),sub_self]

lemma eval_elementary (L : Multiset ℚ) {x : ℚ} (hx : x≠0) :
    eval x (product L) = x^L.card * eval x⁻¹ (elementary L) := by
  induction L using Multiset.induction_on with
  | empty => simp [elementary,product]
  | cons a L ih =>
    rw [product_cons,elementary_cons,Multiset.card_cons,pow_succ,eval_mul,eval_add,
      eval_X,eval_C,ih,eval_mul,eval_add,eval_one,eval_mul,eval_C,eval_X]
    field_simp

theorem moments_determine {L M : Multiset ℚ} (card : L.card=M.card)
    (low : ∀ j, 0<j → j≤L.card → moment L j = moment M j) : L=M := by
  have e : elementary L = elementary M := by
    ext i
    by_cases hi : i≤L.card
    · exact newton_low (k:=L.card+1) (fun j hj hl => low j hj (by omega)) i (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt ((elementary_bound L).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((elementary_bound M).trans_lt (by omega))]
  apply product_injective
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro x hx
  change x≠0 at hx
  change eval x (product L) = eval x (product M)
  rw [eval_elementary L hx,eval_elementary M hx,e,card]

end D7.RowRec
