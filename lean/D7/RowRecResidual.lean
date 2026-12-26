import D7.RowRecDistinct

/-!
# The common divisor in the second budget

The divisor retains all copies of inactive sizes and all but h copies
of each active size. Its degree and divisibility are proved from the
actual size multiset, independently of cancellations between columns.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def residual (M : Multiset ℕ) (h : ℕ) (S : Finset ℕ) : Poly :=
  ∏ p ∈ M.toFinset, lin p^(M.count p - if p∈S then h else 0)

variable {L M : Multiset ℕ} {h : ℕ} {S : Finset ℕ} {f g : ℕ → ℚ}

lemma residual_factor (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p) :
    residual M h S * (∏ p ∈ S, lin p^h) = base M := by
  have eq : ∏ p ∈ S, lin p^h =
      ∏ p ∈ M.toFinset, lin p^(if p∈S then h else 0) := by
    have he : S = M.toFinset.filter (fun p => p∈S) :=
      (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr sub)).symm
    conv_lhs => rw [he,Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split <;> simp
  rw [residual,eq,←Finset.prod_mul_distrib,base_product]
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_add,Nat.sub_add_cancel]
  split
  · exact cost p ‹_›
  · exact Nat.zero_le _

lemma residual_monic (M : Multiset ℕ) (h : ℕ) (S : Finset ℕ) : (residual M h S).Monic :=
  monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)

lemma residual_degree (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p) :
    (residual M h S).natDegree + h*S.card=M.card := by
  have hm : (∏ p ∈ S, lin p^h).Monic :=
    monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)
  have e := congrArg natDegree (residual_factor sub cost)
  rw [(residual_monic _ _ _).natDegree_mul hm,base_degree,
    natDegree_prod_of_monic S (fun p => lin p^h) (fun p _ => (monic_X_add_C (p:ℚ)).pow _)] at e
  simpa only [lin,natDegree_pow,natDegree_X_add_C,mul_one,Finset.sum_const,smul_eq_mul,
    mul_comm] using e

lemma residual_divides (sub : S ⊆ M.toFinset) (cost : ∀ p ∈ S, h≤M.count p)
    (g : ℕ → ℚ) (zero : ∀ p, p∉S → g p=0) : residual M h S ∣ column M h g := by
  apply Finset.dvd_sum
  intro p _
  by_cases hp : p∈S
  · apply dvd_mul_of_dvd_right
    refine ⟨∏ q ∈ S.erase p, lin q^h,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero h (show lin p≠0 from X_add_C_ne_zero _))
    rw [kernel_clear _ _ _ (cost p hp),mul_left_comm,Finset.mul_prod_erase S (fun p => lin p^h) hp,
      residual_factor sub cost]
  · simp [zero p hp]

lemma trim_bound (L : Multiset ℕ) : (base L).divX.natDegree ≤ L.card-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_divX]
  exact coeff_eq_zero_of_natDegree_lt (by rw [base_degree]; omega)

lemma trim_top (hl : 0<L.card) : (base L).divX.coeff (L.card-1)=1 := by
  rw [coeff_divX,Nat.sub_add_cancel hl]
  have h := (base_monic L).coeff_natDegree
  rwa [base_degree] at h

lemma trim_monic (hl : 0<L.card) : (base L).divX.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (trim_bound L) (trim_top hl)

lemma trim_degree (hl : 0<L.card) : (base L).divX.natDegree=L.card-1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (trim_bound L) (by rw [trim_top hl]; exact one_ne_zero)

lemma Relation.trim_strict (s : Sizes L M h) (r : Relation L M h f g) :
    (column L h f).divX.natDegree < (base L).divX.natDegree := by
  rw [trim_degree s.posL]
  have := s.lower
  have := s.upper
  exact natDegree_divX_le.trans_lt ((natDegree_column _ _ _ r.left).trans_lt (by omega))

def offset (L : Multiset ℕ) (h : ℕ) (f : ℕ → ℚ) :=
  eval 0 (column L h f) / eval 0 (base L)

lemma Relation.cleared (s : Sizes L M h) (r : Relation L M h f g) :
    (column L h f).divX*(base M-C (eval 0 (base M))) =
      (base L).divX*(C (eval 0 (base M)*offset M h g)-column M h g) := by
  rw [offset,mul_div_cancel₀ _ (base_at_zero s.right),←undiv]
  have he := r.cross
  rw [Cross] at he
  linear_combination X*he - (base L).divX*undiv (column M h g)

end D7.RowRec
