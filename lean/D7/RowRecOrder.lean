import D7.RowRecColumn

/-!
# Separating one-side columns

At -p every term except the p-term contains the full p-factor of P.
If the column is a nonzero constant, every multiplicity must be exactly
k. At the least size all remaining linear factors are strictly positive;
their product has strictly positive derivative if there is another size.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {k p : ℕ} {f : ℕ → ℚ}

lemma lin_zero (p : ℕ) : eval (-(p:ℚ)) (lin p) = 0 := by simp [lin]

lemma absent_nonzero (p : ℕ) (L : Multiset ℕ) (h : p ∉ L) :
    eval (-(p:ℚ)) (base L) ≠ 0 := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons q L ih =>
    rw [base_cons,eval_mul,eval_add,eval_X,eval_C]
    have ne : p ≠ q := fun e => h (Multiset.mem_cons.mpr (Or.inl e))
    exact mul_ne_zero (by have e : (p:ℚ) ≠ q := Nat.cast_injective.ne ne; exact fun h => e (by linarith))
      (ih (fun e => h (Multiset.mem_cons.mpr (Or.inr e))))

lemma others_nonzero (p : ℕ) (L : Multiset ℕ) :
    eval (-(p:ℚ)) (base (others L p)) ≠ 0 :=
  absent_nonzero p _ (fun h => (Multiset.mem_filter.mp h).2 rfl)

lemma remainder_dvd (k : ℕ) (f : ℕ → ℚ) (hp : p ∈ L) :
    lin p^L.count p ∣ column L k f - C (f p) * kernel L k p := by
  rw [column,←Finset.add_sum_erase _ _ (Multiset.mem_toFinset.mpr hp),add_sub_cancel_left]
  apply Finset.dvd_sum
  intro q hq
  exact dvd_mul_of_dvd_right (kernel_other L k (Finset.mem_erase.mp hq).1.symm) _

lemma at_root {P : Poly} (h : lin p ∣ P) : eval (-(p:ℚ)) P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [eval_mul,lin_zero,zero_mul]

lemma at_double {P : Poly} (h : lin p^2 ∣ P) :
    eval (-(p:ℚ)) (derivative P) = 0 := by
  obtain ⟨Q,rfl⟩ := h
  rw [derivative_mul,derivative_pow]
  simp [eval_mul,eval_pow,lin_zero]

lemma read_root (k : ℕ) (f : ℕ → ℚ) (hp : p ∈ L) :
    eval (-(p:ℚ)) (column L k f) = f p * eval (-(p:ℚ)) (kernel L k p) := by
  have h := at_root ((dvd_pow_self _ (Multiset.count_ne_zero.mpr hp)).trans
    (remainder_dvd k f hp))
  rwa [eval_sub,eval_mul,eval_C,sub_eq_zero] at h

/-- Once the constant is zero, cancel exactly m_p-k factors before
evaluation. This also covers m_p>k, where direct evaluation gives zero. -/
theorem column_zero (hk : 0<k) (hf : supported L k f) (hz : column L k f = 0) :
    ∀ p, f p=0 := by
  intro p
  rcases lt_or_ge (L.count p) k with lt|ge
  · exact hf p lt
  have hp := Multiset.count_pos.mp (hk.trans_le ge)
  have h := remainder_dvd k f hp
  rw [hz,zero_sub,dvd_neg,kernel,mul_left_comm] at h
  have h' := (pow_dvd_pow (lin p) (show L.count p-k+1≤L.count p by omega)).trans h
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _))] at h'
  have he := at_root h'
  rw [eval_mul,eval_C] at he
  exact (mul_eq_zero.mp he).resolve_right (others_nonzero _ _)

lemma constant_multiplicity {a : ℚ} (ha : a≠0) (hf : supported L k f)
    (hc : column L k f=C a) (hp : p ∈ L) : L.count p=k := by
  have h := read_root k f hp
  rw [hc,eval_C] at h
  rcases lt_trichotomy (L.count p) k with lt|eq|gt
  · rw [hf p lt,zero_mul] at h
    exact False.elim (ha h)
  · exact eq
  · rw [kernel,eval_mul,eval_pow,lin_zero,zero_pow (by omega),zero_mul,mul_zero] at h
    exact False.elim (ha h)

lemma above_positive (p : ℕ) (L : Multiset ℕ) (h : ∀ q ∈ L, p<q) :
    0 < eval (-(p:ℚ)) (base L) ∧
    0 ≤ eval (-(p:ℚ)) (derivative (base L)) ∧
    (L ≠ 0 → 0 < eval (-(p:ℚ)) (derivative (base L))) := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons q L ih =>
    obtain ⟨h₁,h₂,_⟩ := ih (fun i hi => h i (Multiset.mem_cons.mpr (Or.inr hi)))
    have hq : 0 < -(p:ℚ) + q := by
      rw [add_comm,←sub_eq_add_neg,sub_pos]
      exact Nat.cast_lt.mpr (h q (Multiset.mem_cons.mpr (Or.inl rfl)))
    rw [base_cons,derivative_mul]
    simp only [map_add,derivative_X,derivative_C,add_zero,one_mul,eval_mul,eval_add,
      eval_X,eval_C]
    have pos := add_pos_of_pos_of_nonneg h₁ (mul_nonneg hq.le h₂)
    exact ⟨mul_pos hq h₁,pos.le,fun _ => pos⟩

lemma least_derivative (p : ℕ) (L : Multiset ℕ) (min : ∀ q ∈ L, p≤q)
    (sm : L.count p < L.card) :
    0 < eval (-(p:ℚ)) (derivative (base (others L p))) := by
  apply (above_positive p _ _).2.2
  · intro h
    apply sm.ne
    apply Multiset.count_eq_card.mpr
    intro q hq
    exact (not_ne_iff.mp (Multiset.filter_eq_nil.mp h q hq)).symm
  · intro q hq
    obtain ⟨hq,ne⟩ := Multiset.mem_filter.mp hq
    exact lt_of_le_of_ne (min _ hq) ne.symm

lemma constant_impossible {a : ℚ} (ha : a≠0) (hf : supported L k f)
    (hc : column L k f=C a) (hk : 2≤k) (hs : k<L.card) : False := by
  obtain ⟨p,hp,min⟩ := Multiset.exists_min_image id
    (Multiset.card_pos.mp (show 0<L.card by omega))
  have he := constant_multiplicity ha hf hc hp
  have hw := at_double ((pow_dvd_pow (lin p) (show 2≤L.count p by omega)).trans
    (remainder_dvd k f hp))
  rw [hc,kernel,he,Nat.sub_self,pow_zero,one_mul,map_sub,derivative_C,derivative_mul,
    derivative_C,zero_mul,zero_add,zero_sub,eval_neg,eval_mul,eval_C,neg_eq_zero] at hw
  have hz := (mul_eq_zero.mp hw).resolve_right (least_derivative p L min (he.trans_lt hs)).ne'
  have h := read_root k f hp
  rw [hc,eval_C,hz,zero_mul] at h
  exact ha h

/-- The second alternative is precisely the first-order repeated-size test. -/
theorem column_injective (hf : supported L k f)
    (range : (2≤k ∧ k<L.card) ∨ (k=1 ∧ ∃ p, 1<L.count p))
    (vanish : (column L k f).divX=0) : ∀ p, f p=0 := by
  have h := divX_mul_X_add (column L k f)
  rw [vanish,zero_mul,zero_add] at h
  have hk : 0<k := by rcases range with h|h <;> omega
  apply column_zero hk hf
  by_cases hz : (column L k f).coeff 0=0
  · rw [hz,map_zero] at h
    exact h.symm
  rcases range with ⟨h₁,h₂⟩|⟨rfl,p,hp⟩
  · exact False.elim (constant_impossible hz hf h.symm h₁ h₂)
  · have he := constant_multiplicity hz hf h.symm
      (Multiset.count_pos.mp (show 0<L.count p by omega))
    omega

end D7.RowRec
