import D7.RowRecGroups

/-!
# The exact first-changing columns

For the term at size p remove k copies of its linear factor. A nonzero
term can only come from a group with at least k members. Thus D below
is represented by a polynomial after multiplication by the size product,
before applying the operator that deletes the constant.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def lin (p : ℕ) : Poly := X+C (p:ℚ)

def others (L : Multiset ℕ) (p : ℕ) := L.filter fun q => q≠p

def kernel (L : Multiset ℕ) (k p : ℕ) : Poly :=
  lin p^(L.count p-k) * base (others L p)

def column (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) :=
  ∑ p ∈ L.toFinset, C (f p) * kernel L k p

def supported (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) : Prop :=
  ∀ p, L.count p < k → f p=0

lemma base_split (L : Multiset ℕ) (p : ℕ) :
    base L = lin p^L.count p * base (others L p) := by
  induction L using Multiset.induction_on with
  | empty => simp [others]
  | cons q L ih =>
    rw [base_cons,ih,Multiset.count_cons]
    unfold others
    rw [Multiset.filter_cons]
    by_cases h : q=p
    · subst q
      simp [lin,pow_succ]
      ring
    · rw [ite_eq_right (Ne.symm h),ite_eq_left h,Multiset.singleton_add,base_cons]
      ring

lemma kernel_clear (L : Multiset ℕ) (k p : ℕ) (hp : k≤L.count p) :
    lin p^k * kernel L k p = base L := by
  rw [kernel,←mul_assoc,←pow_add,Nat.add_sub_of_le hp,←base_split]

lemma kernel_other (L : Multiset ℕ) (k : ℕ) {p q : ℕ} (ne : p≠q) :
    lin p^L.count p ∣ kernel L k q := by
  apply dvd_mul_of_dvd_right
  rw [base_split (others L q) p,others,Multiset.count_filter,ite_eq_left ne]
  exact dvd_mul_right _ _

lemma column_eval (L : Multiset ℕ) (k : ℕ) (f : ℕ → ℚ) (hf : supported L k f)
    (v : ℚ) (hv : regular L v) :
    eval v (column L k f) = eval v (base L)*fractions L k f v := by
  rw [column,eval_finsetSum,fractions,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eval_mul,eval_C]
  rcases lt_or_ge (L.count p) k with lt|ge
  · rw [hf p lt,zero_mul,zero_div,mul_zero]
  · have hn := hv p (Multiset.mem_toFinset.mp hp)
    rw [←kernel_clear L k p ge,eval_mul,eval_pow,lin,eval_add,eval_X,eval_C]
    field_simp

lemma supported_change {A B : Side} {z : ℕ → ℚ} {k : ℕ} (same : profile A=profile B)
    (low : earlier z A B k) : supported (profile A) k (change z A B k) :=
  fun _ => short_change same low

def PD (z : ℕ → ℚ) (A B : Side) (k : ℕ) := column (profile A) k (change z A B k)

theorem PD_eval {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (low : earlier z A B k) (v : ℚ)
    (hv : regular (profile A) v) :
    eval v (PD z A B k) =
      eval v (base (profile A))*fractions (profile A) k (change z A B k) v :=
  column_eval _ _ _ (supported_change same low) _ hv

theorem first_column {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k (delta z A B) = C ((-1:ℚ)^(k-1))*PD z A B k := by
  apply regular_ext (profile A)
  intro v hv
  rw [eval_mul,eval_mul,eval_C,eval_C,PD_eval same low v hv,←mul_assoc]
  exact first_column_at same hk low v hv

theorem F_column {A B : Side} {z : ℕ → ℚ} {k : ℕ} (h : ℕ)
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k ((F h (direction z) A - F h (direction z) B).comp (X-1)) =
      C ((-1:ℚ)^(k-1))*PD z A B k := by
  rw [first_F z h k A B (jet_earlier same low),first_column same hk low]

theorem G_column {A B : Side} {z : ℕ → ℚ} {k : ℕ}
    (same : profile A=profile B) (hk : 0<k) (low : earlier z A B k) :
    C (k:ℚ) * jet k ((G (direction z) A - G (direction z) B).comp (X-1)) =
      C ((-1:ℚ)^(k-1))*(PD z A B k).divX := by
  rw [first_G z k A B (jet_earlier same low),←divX_C_mul,first_column same hk low,divX_C_mul]

end D7.RowRec
