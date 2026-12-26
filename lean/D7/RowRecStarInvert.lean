import D7.RowRecStarTotal

/-!
# Reading the highest changing terminal label

The second reciprocal substitution is in the label variable.
A single scaling by the greatest relevant degree keeps every width
regular, including those whose leading labels had cancelled.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (formalZ LabelField JointField labelSum varY constY embedY varY_ne)

def reLabel : Poly →+* JointField :=
  eval₂RingHom (((embedY LabelField).comp C).comp ((embedY ℚ).comp C)) (varY LabelField)⁻¹

lemma reLabel_C (c : ℚ) : reLabel (C c) = constY (constY c) := eval₂_C _ _

lemma reLabel_X : reLabel X = (varY LabelField)⁻¹ := eval₂_X _ _

lemma reLabel_row (c : Row) :
    reLabel (form curve c) = labelSum (varY LabelField)⁻¹ c := by
  simp [form,curve,reLabel_X,labelSum,map_multiset_sum,Function.comp_def]

lemma scaled_monomial (c : ℚ) {n i : ℕ} (hi : i ≤ n) :
    AtValue 0 (varY LabelField^n * reLabel (C c * X^i)) (if i=n then constY c else 0) := by
  have h := mul_inv_cancel₀ (pow_ne_zero i (varY_ne LabelField))
  rw [map_mul,map_pow,reLabel_X,reLabel_C,inv_pow,mul_left_comm]
  have r : varY LabelField^n * (varY LabelField^i)⁻¹ = varY LabelField^(n-i) := by
    conv => lhs; lhs; rhs; rw [←Nat.sub_add_cancel hi]
    rw [pow_add,mul_assoc,h,mul_one]
  rw [r]
  have k := (at_literal 0 (constY c)).mul ((at_var 0).pow (n-i))
  by_cases e : i=n
  · simpa only [e,Nat.sub_self,pow_zero,mul_one,ite_true] using k
  simpa only [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hi e)).ne',mul_zero,ite_eq_right e] using k

lemma scaled_label (P : Poly) {n : ℕ} (h : P.natDegree≤n) :
    AtValue 0 (varY LabelField^n * reLabel P) (constY (P.coeff n)) := by
  have w := at_fin_sum P.support (fun i => varY LabelField^n * reLabel (C (P.coeff i) * X^i))
    (fun i => if i=n then constY (P.coeff i) else 0)
    (fun i hi => scaled_monomial (P.coeff i) ((le_natDegree_of_mem_supp _ hi).trans h))
  rw [←Finset.mul_sum,←map_sum,←P.as_sum_support_C_mul_X_pow,Finset.sum_ite_eq'] at w
  by_cases hn : n∈P.support
  · rw [ite_eq_left hn] at w
    exact w
  rw [ite_eq_right hn] at w
  rw [notMem_support_iff.mp hn,show constY (0:ℚ)=0 by simp [constY]]
  exact w

lemma tip_share (p : ℕ) :
    D7.Zero.typeShare (varY ℚ) (constY 1) (D7.Zero.tipIndex p)=D7.Zero.psi formalZ p := by
  rw [D7.Zero.terminal_response,D7.Zero.response,D7.Zero.psi,D7.Zero.onFactor,
    ←neg_div_neg_eq (varY ℚ^p),neg_sub]
  rfl

lemma psi_independent {S : Finset ℕ} (c : ℕ → ℚ) (hp : ∀ p ∈ S, 0<p)
    (eq : ∑ p ∈ S, D7.Zero.psi formalZ p*constY (c p)=0) :
    ∀ p ∈ S, c p=0 := by
  let T := S.image D7.Zero.tipIndex
  have prop : ∀ k ∈ T, 0<k.1 ∧ k.2=0 := by
    intro k hk
    obtain ⟨p,hm,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨hp p hm,rfl⟩
  have h : ∀ k ∈ T, c k.1=0 := by
    apply D7.Zero.type_shares_independent 1 (fun k => c k.1) one_ne_zero
      (fun k hk => (prop k hk).1) (.inr fun k hk => (prop k hk).2)
    have inj : Function.Injective D7.Zero.tipIndex := fun _ _ e => congrArg Prod.fst e
    rw [show T=S.image D7.Zero.tipIndex from rfl,Finset.sum_image inj.injOn]
    simp only [tip_share]
    exact eq
  exact fun p hm => h _ (Finset.mem_image_of_mem _ hm)

end D7.RowRec
