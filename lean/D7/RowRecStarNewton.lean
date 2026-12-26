import D7.RowRecStarWord

/-!
# Newton's relation with external row forms

An index i in the logarithmic derivative adds one row form and
removes i+1 powers of X. Only index zero preserves the total order.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

def starDirection (z : ℚ) (i : ℕ) : Vector := fun j => (z^j)^i

lemma terminal_elementary (z : ℚ) (c : Row) (j : ℕ) :
    elementary (j • (c.map fun i => z^i)) = (terminalSeries 1 z c)^j := by
  rw [elementary,Multiset.map_nsmul,Multiset.prod_nsmul,Multiset.map_map]
  simp only [terminalSeries,map_one,Function.comp_def,mul_comm X]

lemma terminal_moment (z : ℚ) (c : Row) (j i : ℕ) :
    moment (j • (c.map fun l => z^l)) i = (j:ℚ)*form (starDirection z i) c := by
  rw [moment,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul,Multiset.map_map]
  rfl

lemma terminal_newton (z : ℚ) (c : Row) (j n : ℕ) :
    ((n:ℚ)+1)*((terminalSeries 1 z c)^j).coeff (n+1) =
      ∑ i∈Finset.range (n+1), (-1:ℚ)^i*j *
        (form (starDirection z (i+1)) c * ((terminalSeries 1 z c)^j).coeff (n-i)) := by
  rw [mul_comm,←terminal_elementary,newton]
  simp only [terminal_moment,mul_assoc]

lemma sample_newton (A : Side) (z : ℚ) (j n : ℕ) (L : List Vector) :
    ((n:ℚ)+1)*sampleCoeff A z j (n+1) L =
      ∑ i∈Finset.range (n+1), (-1:ℚ)^i*j *
        sampleCoeff A z j (n-i) (starDirection z (i+1)::L) := by
  unfold sampleCoeff
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c _
  rw [mul_left_comm,terminal_newton,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [multi_cons]
  ring

variable {A U : Side} {m : ℕ}

lemma Agree.low_sample (h : Agree A U m) (z : ℚ) (j n : ℕ) (L : List Vector)
    (lt : n+L.length<m) : sampleCoeff A z j n L=sampleCoeff U z j n L := by
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases n with
    | zero =>
      rw [sample_power,sample_power,h.projections _ (by omega)]
    | succ n =>
      apply mul_left_cancel₀ (show (n:ℚ)+1≠0 by positivity)
      rw [sample_newton,sample_newton]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega) _ (by rw [List.length_cons];omega)]

lemma Agree.raise_sample (h : Agree A U m) (z : ℚ) (n : ℕ) (L : List Vector)
    (le : n+1+L.length≤m) (eq : sampleCoeff A z 1 (n+1) L=sampleCoeff U z 1 (n+1) L) :
    sampleCoeff A z 1 n (starDirection z 1::L)=sampleCoeff U z 1 n (starDirection z 1::L) := by
  have e := congrArg (((n:ℚ)+1)*·) eq
  rw [sample_newton,sample_newton,←sub_eq_zero,←Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at e
  · simpa only [pow_zero,Nat.cast_one,one_mul,Nat.sub_zero,zero_add,sub_eq_zero] using e
  intro i hi ne
  have w := Finset.mem_range.mp hi
  rw [h.low_sample z 1 _ _ (by rw [List.length_cons];omega),sub_self]

end D7.RowRec
