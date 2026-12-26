import D7.RowRecNormal

/-!
# Cancellation at one size on two equal profiles

For a doubled profile, divisibility of its column by P already excludes
all coefficients supported on groups of size below the order. This is
the polynomiality argument needed before comparing the two alignments.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {k p : ℕ} {f : ℕ → ℚ}

lemma excess_zero (hp : k≤L.count p)
    (hd : lin p^(L.count p-k+1) ∣ column L k f) (hk : 0<k) : f p=0 := by
  have hm := Multiset.count_pos.mp (hk.trans_le hp)
  have rem := (pow_dvd_pow (lin p) (show L.count p-k+1≤L.count p by omega)).trans
    (remainder_dvd k f hm)
  have h := dvd_sub hd rem
  rw [sub_sub_cancel,kernel,mul_left_comm,pow_succ,
    mul_dvd_mul_iff_left (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _))] at h
  have he := at_root h
  rw [eval_mul,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_right (others_nonzero _ _)

lemma reduce_support (hs : supported (L+L) k f) (hk : 0<k)
    (hd : base L ∣ column (L+L) k f) : supported L k f := by
  intro p lt
  rcases lt_or_ge ((L+L).count p) k with h|h
  · exact hs _ h
  apply excess_zero h _ hk
  apply dvd_trans _ hd
  rw [base_split L p]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow
  rw [Multiset.count_add] at h ⊢
  omega

lemma double_kernel {p : ℕ} (h : k≤L.count p) :
    kernel (L+L) k p = base L * kernel L k p := by
  apply mul_left_cancel₀ (pow_ne_zero k (show lin p≠0 from X_add_C_ne_zero _))
  rw [kernel_clear _ _ _ (by rw [Multiset.count_add]; omega),base_add,
    mul_left_comm,kernel_clear L k p h]

lemma double_column (hs : supported L k f) :
    column (L+L) k f = base L * column L k f := by
  rw [column,column,Multiset.toFinset_add,Finset.union_idempotent,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (L.count p) k with lt|ge
  · simp [hs p lt]
  · rw [double_kernel ge,mul_left_comm]

lemma early_total (mix : Mixed L) (hk : 0<k) (hs : supported (L+L) k f)
    {T : Poly} (h : base L*T=column (L+L) k f) (hv : T.divX=0) :
    T=0 ∧ ∀ p, f p=0 := by
  have hf := reduce_support hs hk ⟨T,h.symm⟩
  rw [double_column hf] at h
  have he := mul_left_cancel₀ (base_monic _).ne_zero h
  rw [he] at hv
  have hz := mixed_injective mix hk hf hv
  exact ⟨by rw [he]; simp [column,hz],hz⟩

lemma factor_dvd {p : ℕ} : lin p^L.count p ∣ base L := by
  rw [base_split L p]
  exact dvd_mul_right _ _

lemma inactive_dvd (hp : f p=0) : lin p^L.count p ∣ column L k f := by
  by_cases h : p ∈ L
  · simpa [hp] using remainder_dvd k f h
  · simp [Multiset.count_eq_zero.mpr h]

lemma double_total_dvd {p : ℕ} {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (eq : base L*T=column (L+L) (j+l) c + column L j f * column L l g)
    (hf : f p=0 ∨ g p=0) :
    lin p^(L.count p) ∣ column (L+L) (j+l) c := by
  rw [eq_sub_of_add_eq eq.symm]
  apply dvd_sub (dvd_mul_of_dvd_left factor_dvd _)
  rcases hf with h|h
  · exact dvd_mul_of_dvd_left (inactive_dvd h) _
  · exact dvd_mul_of_dvd_right (inactive_dvd h) _

lemma short_total {j l : ℕ} {g c : ℕ → ℚ} {T : Poly}
    (eq : base L*T=column (L+L) (j+l) c + column L j f * column L l g)
    (hc : supported (L+L) (j+l) c) (lt : L.count p < j+l)
    (hf : f p=0 ∨ g p=0) : c p=0 := by
  rcases lt_or_ge ((L+L).count p) (j+l) with h|h
  · exact hc p h
  apply excess_zero h _ (by omega)
  apply dvd_trans _ (double_total_dvd eq hf)
  apply pow_dvd_pow
  rw [Multiset.count_add] at h ⊢
  omega

end D7.RowRec
