import D7.RowRecCross

/-!
# Moments at infinity for any polynomial column

Removing a denominator one factor at a time gives a recurrence for
the descending coefficients. It proves the signed multichoose factor
without Laurent series and works for both equal and unequal profiles.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def atInfinity (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :=
  ∑ p ∈ L.toFinset, (p:ℚ)^i * f p

def weighted (f : ℕ → ℚ) (p : ℕ) := (p:ℚ)*f p

lemma weighted_moment (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :
    atInfinity L (weighted f) i = atInfinity L f (i+1) := by
  simp only [atInfinity,weighted,pow_succ,mul_assoc]

variable {L : Multiset ℕ} {k : ℕ} {f : ℕ → ℚ}

lemma supported_lower (h : supported L (k+1) f) : supported L k f :=
  fun p hp => h p (by omega)

lemma supported_weighted (h : supported L k f) : supported L k (weighted f) := by
  intro p hp
  rw [weighted,h p hp,mul_zero]

lemma column_step (h : supported L (k+1) f) :
    column L k f = X*column L (k+1) f + column L (k+1) (weighted f) := by
  rw [column,column,column,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) (k+1) with lt|ge
  · simp [weighted,h p lt]
  · have e : kernel L k p = lin p*kernel L (k+1) p := by
      rw [kernel,kernel,show L.count p-k=L.count p-(k+1)+1 by omega,pow_succ]
      ring
    rw [e,lin,weighted,map_mul]
    ring

lemma column_start (L : Multiset ℕ) (f : ℕ → ℚ) :
    column L 0 f=C (atInfinity L f 0)*base L := by
  have hk (p : ℕ) : kernel L 0 p=base L := by
    simpa using kernel_clear L 0 p (Nat.zero_le _)
  simp only [column,atInfinity,pow_zero,one_mul,hk,map_sum,Finset.sum_mul]

lemma column_top (h : supported L k f) (hk : k≤L.card) :
    (column L k f).coeff (L.card-k)=atInfinity L f 0 := by
  induction k with
  | zero =>
    have he := (base_monic L).coeff_natDegree
    rw [base_degree] at he
    rw [column_start,Nat.sub_zero,coeff_C_mul,he,mul_one]
  | succ k ih =>
    have e := ih (supported_lower h) (by omega)
    rw [column_step h,show L.card-k=L.card-(k+1)+1 by omega,coeff_add,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le
        (natDegree_column _ _ _ (supported_weighted h))),add_zero] at e
    exact e

lemma descending (k i : ℕ) (f : ℕ → ℚ) (h : supported L k f)
    (hi : k+i≤L.card) (low : ∀ n, n < i → atInfinity L f n=0) :
    (column L k f).coeff (L.card-k-i) =
      (-1:ℚ)^i * (k.multichoose i:ℚ) * atInfinity L f i := by
  induction i generalizing k f with
  | zero =>
    rw [Nat.sub_zero,column_top h (by omega),Nat.multichoose_eq]
    simp
  | succ i ih =>
    induction k with
    | zero =>
      rw [column_start,low 0 (by omega),map_zero,zero_mul,coeff_zero,Nat.multichoose_zero_succ]
      simp
    | succ k ihk =>
      have a := ihk (supported_lower h) (by omega)
      have b := ih (k+1) (weighted f) (supported_weighted h) (by omega)
        (fun n hn => by rw [weighted_moment,low _ (by omega)])
      rw [weighted_moment] at b
      rw [column_step h,show L.card-k-(i+1)=L.card-(k+1)-(i+1)+1 by omega,coeff_add,
        coeff_X_mul,show L.card-(k+1)-(i+1)+1=L.card-(k+1)-i by omega,b] at a
      rw [Nat.multichoose_succ_succ,Nat.cast_add,pow_succ]
      rw [pow_succ] at a
      linear_combination a

theorem moments_at_infinity {d : ℕ} (hk : 0<k) (h : supported L k f)
    (bound : (column L k f).natDegree + k + d ≤ L.card) :
    ∀ i, i<d → atInfinity L f i=0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hh := descending k i f h (by omega) (fun n hn => ih n hn (hn.trans hi))
    rw [coeff_eq_zero_of_natDegree_lt (by omega),Nat.multichoose_eq] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))

theorem Obstruction.moments {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) :
    ∀ i, i<L.card-(j+l) → atInfinity L c i=0 := by
  have h := moments_at_infinity (d:=L.card-(j+l)) (add_pos e.start (e.start.trans_le e.order))
    e.both (by rw [Multiset.card_add]; have := e.bound; have := e.limit; omega)
  simpa only [atInfinity,Multiset.toFinset_add,Finset.union_idempotent] using h

end D7.RowRec
