import D7.Rival
import D7.Multiplicity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Reverse

/-!
# The positive child polynomials and the moment coordinates

The Taylor polynomial is reversed to give the actual product of
1 + (s - label) x. Coefficient zero in Taylor order is the highest
coefficient of the positive child polynomial.
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace D7.Moments
open Ratio Low

def f (p : Row) (s : ℚ) : Poly :=
  (p.map (fun u : ℕ => 1 + C (s-u)*X)).prod

theorem reversed (p : Row) (s : ℚ) : (taylor s (poly p)).reverse = f p s := by
  induction p using Multiset.induction_on with
  | empty => simp [poly,f,reverse,reflect_one]
  | cons k p ih =>
    have e : poly (k ::ₘ p) = (X-C (k:ℚ))*poly p := by simp [poly]
    rw [e,taylor_mul,reverse_mul_of_domain,ih,map_sub,taylor_X,taylor_C,
      add_sub_assoc,←map_sub,reverse_add_C]
    simp [f,reverse,reflect_one_X]

def B (p : Row) (s : ℚ) (i : ℕ) := (taylor s (poly p)).coeff i

lemma coefficient (p : Row) (s : ℚ) {i : ℕ} (h : i≤p.card) :
    (f p s).coeff (p.card-i) = B p s i := by
  rw [←reversed,coeff_reverse,natDegree_taylor,Ratio.degree,revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self h]
  rfl

lemma zero (p : Row) (s : ℚ) : B p s 0 = eval s (poly p) := taylor_coeff_zero _ _

lemma one (p : Row) (s : ℚ) : B p s 1 = eval s (derivative (poly p)) := taylor_coeff_one _ _

lemma two (p : Row) (s : ℚ) : B p s 2 = eval s (derivative (derivative (poly p))) / 2 := by
  rw [←taylor_coeff_one,taylor_derivative,coeff_derivative]
  norm_num [B]

def U (p : Row) (s : ℚ) (M : ℕ → ℚ) :=
  ∑ i ∈ Finset.range (p.card-1), B p s i * M (p.card-i)

def V (p : Row) (s : ℚ) (M : ℕ → ℚ) :=
  ∑ i ∈ Finset.range p.card, B p s i * M (p.card+1-i)

def R (p : Row) (s : ℚ) (M : ℕ → ℚ) := V p s M / U p s M

theorem actual_U (p : Row) (s : ℚ) (M : ℕ → ℚ) :
    U p s M = ∑ i ∈ Finset.range (p.card-1), (f p s).coeff (p.card-i) * M (p.card-i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [coefficient p s (by rw [Finset.mem_range] at hi; omega)]

theorem actual_V (p : Row) (s : ℚ) (M : ℕ → ℚ) :
    V p s M = ∑ i ∈ Finset.range p.card, (f p s).coeff (p.card-i) * M (p.card+1-i) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [coefficient p s (Finset.mem_range.mp hi).le]

def tailSum (p : Row) (s : ℚ) (start count : ℕ) (e : ℚ) :=
  ∑ k ∈ Finset.range count, B p s (k+start) * e^k

lemma tail_zero (p : Row) (s : ℚ) (start : ℕ) {count : ℕ} (hc : 0<count) :
    tailSum p s start count 0 = B p s start := by
  rw [tailSum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hc)]
  · simp
  intro k _ hk
  rw [zero_pow hk,mul_zero]

lemma tail_limit (p : Row) (s : ℚ) (start : ℕ) {count : ℕ} (hc : 0<count) :
    Tendsto (tailSum p s start count) (𝓝[>] 0) (𝓝 (B p s start)) := by
  have h : Continuous (tailSum p s start count) := by unfold tailSum; fun_prop
  rw [←tail_zero p s start hc]
  exact h.continuousWithinAt

end D7.Moments
