import D7.RowRecPerturb
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary symmetric formulas and specialization

The two finite sums are the star-coordinate expressions for F and G.
They commute with every specialization of the coordinate ring. G is
indexed here by j-1, so the empty side contributes the empty sum.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R S : Type*} [CommRing R] [CommRing S]

lemma product_coeff (L : Multiset R) (j : ℕ) (hj : j≤L.card) :
    (product L).coeff j = L.esymm (L.card-j) := by
  rw [product,Multiset.prod_X_add_C_eq_sum_esymm,finsetSum_coeff,
    Finset.sum_eq_single_of_mem (L.card-j) (Finset.mem_range.mpr (by omega)),
    coeff_C_mul_X_pow,ite_eq_left (by omega)]
  intro i hi ne
  have lt := Finset.mem_range.mp hi
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

lemma full_coeff (x : ℕ → R) (W : Side) (j : ℕ) (hj : j≤W.card) :
    (full x W).coeff j = (W.map (form x)).esymm (W.card-j) := by
  rw [full,product_coeff _ _ (by rwa [Multiset.card_map]),Multiset.card_map]

theorem F_formula [Nontrivial R] (h : ℕ) (x : ℕ → R) (W : Side) :
    F h x W = ∑ j ∈ Finset.range (W.card+1),
      C ((W.map (form x)).esymm (W.card-j)) * rising x h j := by
  have bound : (full x W).support ⊆ Finset.range (W.card+1) := by
    intro i hi
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  rw [F,transform_apply,sum_eq_of_subset _ (by simp) bound]
  apply Finset.sum_congr rfl
  intro j hj
  rw [full_coeff x W j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem G_formula [Nontrivial R] (x : ℕ → R) (W : Side) :
    G x W = ∑ j ∈ Finset.range W.card,
      C ((W.map (form x)).esymm (W.card-(j+1))) * rising x 1 j := by
  have bound : (full x W).divX.support ⊆ Finset.range W.card := by
    intro i hi
    rw [mem_support_iff,coeff_divX,←mem_support_iff] at hi
    have hle := le_natDegree_of_mem_supp _ hi
    rw [full_degree] at hle
    exact Finset.mem_range.mpr hle
  rw [G,transform_apply,sum_eq_of_subset _ (by simp) bound]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_divX,full_coeff x W (j+1) (Finset.mem_range.mp hj)]

theorem G_elementary [Nontrivial R] (x : ℕ → R) {A B : Side} (same : A.card=B.card) :
    G x A=G x B ↔ ∀ i, i<A.card →
      (A.map (form x)).esymm i = (B.map (form x)).esymm i := by
  constructor
  · intro eq i hi
    rw [G,G,(transform_injective x 1).eq_iff] at eq
    have hc := congrArg (fun P : R[X] => P.coeff (A.card-i-1)) eq
    rw [coeff_divX,coeff_divX,full_coeff _ _ _ (by omega),full_coeff _ _ _ (by omega),
      show A.card-(A.card-i-1+1)=i by omega,show B.card-(A.card-i-1+1)=i by omega] at hc
    exact hc
  · intro h
    rw [G_formula,G_formula,←same]
    apply Finset.sum_congr rfl
    intro j hj
    have lt := Finset.mem_range.mp hj
    rw [h _ (by omega : A.card-(j+1)<A.card)]

variable (φ : R →+* S) (x : ℕ → R)

lemma specialize_form (c : Row) : φ (form x c)=form (φ ∘ x) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    simp only [form,Multiset.map_cons,Multiset.sum_cons,_root_.map_add] at ih ⊢
    rw [ih]
    rfl

lemma specialize_full (W : Side) :
    (full x W).map φ = full (φ ∘ x) W := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    simp only [full,Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,
      map_X,map_C,specialize_form φ x] at ih ⊢
    rw [ih]

lemma specialize_transform (h : ℕ) (P : R[X]) :
    (transform x h P).map φ = transform (φ ∘ x) h (P.map φ) := by
  rw [transform_apply,transform_apply,
    sum_eq_of_subset _ (by simp) (support_map_subset φ P),sum_def,Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rising,Polynomial.map_mul,map_C,Polynomial.map_prod,Polynomial.map_add,
    map_X,coeff_map,Function.comp_apply]

lemma specialize_div (P : R[X]) : P.divX.map φ = (P.map φ).divX := by
  ext i
  rw [coeff_map,coeff_divX,coeff_divX,coeff_map]

theorem specialize_F (h : ℕ) (W : Side) :
    (F h x W).map φ = F h (φ ∘ x) W := by
  rw [F,F,specialize_transform,specialize_full]

theorem specialize_G (W : Side) :
    (G x W).map φ = G (φ ∘ x) W := by
  rw [G,G,specialize_transform,specialize_div,specialize_full]

end D7.RowRec
