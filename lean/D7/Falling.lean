import D7.Translated
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Choose.Basic

/-!
# Coefficients after collecting the input

For any multi-index g, multiply the translated derivative of order g
by the lost factors. The result can equally be obtained by weighting
each original monomial with the exact product of falling factorials.
Coefficients are allowed to cancel before or after the operation.
-/

noncomputable section
open scoped Classical
open MvPolynomial OrderDual
namespace D7.SeriesOps
open Initial

def falling (n g : Mon) : ℚ :=
  ∏ i ∈ g.support, ((n i).descFactorial (g i) : ℚ)

lemma full_product (n g : Mon) (s : Finset ℕᵒᵈ) (h : g.support ⊆ s) :
    falling n g = ∏ i ∈ s, ((n i).descFactorial (g i) : ℚ) :=
  Finsupp.prod_of_support_subset g h
    (fun i k => ((n i).descFactorial k : ℚ)) (by intros; simp)

lemma more (n g : Mon) (i : ℕᵒᵈ) :
    falling n (g + Finsupp.single i 1) = falling n g * ↑((n-g) i) := by
  let S := insert i g.support
  have mem : i ∈ S := Finset.mem_insert_self _ _
  have hg : g.support ⊆ S := Finset.subset_insert _ _
  have hp : (g+Finsupp.single i 1).support ⊆ S := by
    apply Finsupp.support_add.trans
    exact Finset.union_subset hg (Finsupp.support_single_subset.trans
      (Finset.singleton_subset_iff.mpr mem))
  rw [full_product _ _ S hp,full_product _ _ S hg,
    ←Finset.prod_erase_mul _ _ mem,←Finset.prod_erase_mul S
      (fun k => ((n k).descFactorial (g k) : ℚ)) mem]
  have e : ∀ k ∈ S.erase i, (g+Finsupp.single i 1 : Mon) k = g k := by
    intro k hk
    rw [Finsupp.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hk).1,add_zero]
  rw [Finset.prod_congr (s₁:=S.erase i) (s₂:=S.erase i) rfl
      (g:=fun k => ((n k).descFactorial (g k) : ℚ))
      (fun k hk => by rw [e k hk]),Finsupp.add_apply,Finsupp.single_eq_same,
      Nat.descFactorial_succ,Finsupp.tsub_apply,Nat.cast_mul]
  ring

lemma falling_zero (n g : Mon) (hne : ¬g≤n) : falling n g=0 := by
  have ex : ∃ i, n i < g i := by
    by_contra! h
    exact hne h
  obtain ⟨i,hi⟩ := ex
  have hm : i ∈ g.support := Finsupp.mem_support_iff.mpr (by omega)
  exact Finset.prod_eq_zero hm (by simp [Nat.descFactorial_eq_zero_iff_lt.mpr hi])

lemma translate_deriv (i : ℕᵒᵈ) (P : MP) : pderiv i (shift P) = shift (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap,AlgHom.commutes,←C_eq_algebraMap,pderiv_C,map_zero]
  | add p q ih jh => simp only [map_add,ih,jh]
  | mul_X p j ih =>
    have hx : shift (X j) = 1+X j := bind₁_X_right _ _
    rw [map_mul,pderiv_mul,pderiv_mul,ih,hx,map_add,pderiv_one,zero_add,map_add,
      map_mul,map_mul,hx]
    by_cases he : i=j
    · rw [he,pderiv_X_self,map_one]
    · simp [pderiv_X,he]

def Acts (g : Mon) (D : MP →ₗ[ℚ] MP) : Prop :=
  (∀ (n : Mon) (c : ℚ), D (monomial n c) = monomial (n-g) (c*falling n g)) ∧
    ∀ P, D (shift P) = shift (D P)

lemma next_deriv (g : Mon) (i : ℕᵒᵈ) {D : MP →ₗ[ℚ] MP} (h : Acts g D) :
    Acts (g+Finsupp.single i 1) ((pderiv i).toLinearMap.comp D) := by
  constructor
  · intro n c
    change pderiv i (D (monomial n c)) = _
    rw [h.1,pderiv_monomial,tsub_tsub,more,mul_assoc]
  intro P
  change pderiv i (D (shift P)) = shift (pderiv i (D P))
  rw [h.2,translate_deriv]

lemma multi_deriv (g : Mon) : ∃ D, Acts g D := by
  induction g using Finsupp.induction₂ with
  | zero =>
    refine ⟨LinearMap.id,?_,fun P => rfl⟩
    intro n c
    simp [falling]
  | add_single i k g _ _ ih =>
    suffices step : ∀ r, ∃ D, Acts (g+Finsupp.single i r) D from step k
    intro r
    induction r with
    | zero => simpa using ih
    | succ r h =>
      obtain ⟨D,hD⟩ := h
      rw [Finsupp.single_add,←add_assoc]
      exact ⟨_,next_deriv _ i hD⟩

def weighted (P : MP) (g : Mon) : MP :=
  ∑ n ∈ P.support, monomial n (P.coeff n * falling n g)

def differentiated (P : MP) (g : Mon) : MP :=
  ∑ n ∈ P.support, monomial (n-g) (P.coeff n * falling n g)

lemma apply_deriv {g : Mon} {D : MP →ₗ[ℚ] MP} (h : Acts g D) (P : MP) :
    D P = differentiated P g := by
  have e := congrArg D (MvPolynomial.as_sum P)
  rw [e,map_sum]
  exact Finset.sum_congr rfl (fun n _ => h.1 n _)

lemma restored (P : MP) (g : Mon) :
    weighted P g = monomial g 1 * differentiated P g := by
  rw [weighted,differentiated,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [monomial_mul_monomial,one_mul]
  by_cases h : g≤n
  · rw [add_tsub_cancel_of_le h]
  · simp [falling_zero n g h]

theorem collect_derivative (P : MP) (g : Mon) :
    shift (weighted P g) = shift (monomial g 1) * differentiated (shift P) g := by
  obtain ⟨D,h⟩ := multi_deriv g
  rw [restored,map_mul,←apply_deriv h,←apply_deriv h,h.2]

end D7.SeriesOps
