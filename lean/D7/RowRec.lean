import D7.Head
import Mathlib.Algebra.Polynomial.Roots

/-!
# Single-side star coordinates

Use an arbitrary coefficient domain for the specializations of the x's.
A row is a multiset of labels, including repeated labels. The independent
polynomial variable X stands for u after changing basis, and for v before.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

abbrev Row := Multiset ℕ
abbrev Side := Multiset Row
abbrev Poly := ℚ[X]

variable {R : Type*} [CommRing R]

def form (x : ℕ → R) (c : Row) : R := (c.map x).sum

def product (L : Multiset R) : R[X] := (L.map fun a => X + C a).prod

lemma product_cons (a : R) (L : Multiset R) :
    product (a ::ₘ L) = (X + C a) * product L := by
  simp [product]

lemma product_add (L M : Multiset R) :
    product (L+M) = product L * product M := by
  simp [product]

lemma product_neg (L : Multiset R) :
    product L = ((L.map Neg.neg).map (fun a => X - C a)).prod := by
  simp [product,Multiset.map_map,sub_eq_add_neg]

lemma product_monic (L : Multiset R) : (product L).Monic := by
  rw [product_neg]
  exact monic_multisetProd_X_sub_C _

lemma product_degree [Nontrivial R] (L : Multiset R) :
    (product L).natDegree = L.card := by
  rw [product_neg,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma product_injective [IsDomain R] : Function.Injective (product (R:=R)) := by
  intro L M h
  have e := congrArg Polynomial.roots h
  rw [product_neg,product_neg,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at e
  exact Multiset.map_injective neg_injective e

/-- Ascending products, including the empty product. -/
def rising (x : ℕ → R) (h n : ℕ) : R[X] :=
  ∏ i ∈ Finset.range n, (X + C (x (h+i)))

lemma rising_monic (x : ℕ → R) (h n : ℕ) : (rising x h n).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

lemma rising_degree [Nontrivial R] (x : ℕ → R) (h n : ℕ) :
    (rising x h n).natDegree = n := by
  rw [rising,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

def transform (x : ℕ → R) (h : ℕ) : R[X] →+ R[X] where
  toFun p := p.sum fun n a => C a * rising x h n
  map_zero' := by simp
  map_add' p q := sum_add_index _ _ _ (by simp) (by simp [add_mul])

lemma transform_apply (x : ℕ → R) (h : ℕ) (p : R[X]) :
    transform x h p = p.sum (fun n a => C a * rising x h n) := rfl

lemma transform_top [Nontrivial R] (x : ℕ → R) (h : ℕ) {p : R[X]} (hp : p ≠ 0) :
    (transform x h p).coeff p.natDegree = p.coeff p.natDegree := by
  rw [transform_apply,coeff_sum,sum_def,
    Finset.sum_eq_single_of_mem _ (natDegree_mem_support_of_ne_zero hp),coeff_C_mul]
  · have e := (rising_monic x h p.natDegree).coeff_natDegree
    rw [rising_degree] at e
    rw [e,mul_one]
  · intro j hj hn
    have lt := lt_of_le_of_ne (le_natDegree_of_mem_supp _ hj) hn
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by rwa [rising_degree]),mul_zero]

theorem transform_injective [Nontrivial R] (x : ℕ → R) (h : ℕ) :
    Function.Injective (transform x h) := by
  intro p q e
  by_contra ne
  have H := transform_top x h (sub_ne_zero.mpr ne)
  rw [map_sub,e,sub_self,coeff_zero] at H
  exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero (sub_ne_zero.mpr ne)) H.symm

lemma uniform (r : R) (h : ℕ) (p : R[X]) :
    transform (fun _ => r) h p = p.comp (X+C r) := by
  simp [transform_apply,rising,comp_eq_sum_left]

def full (x : ℕ → R) (W : Side) := product (W.map (form x))

def F (h : ℕ) (x : ℕ → R) (W : Side) := transform x h (full x W)

def G (x : ℕ → R) (W : Side) := transform x 1 (full x W).divX

theorem F_iff [IsDomain R] (h : ℕ) (x : ℕ → R) (A B : Side) :
    F h x A = F h x B ↔ A.map (form x) = B.map (form x) := by
  rw [F,F,(transform_injective x h).eq_iff,full,full,product_injective.eq_iff]

theorem divX_iff (P Q : R[X]) :
    P.divX = Q.divX ↔ ∃ a : R, P-Q=C a := by
  constructor
  · intro h
    refine ⟨P.coeff 0-Q.coeff 0,?_⟩
    have hP := divX_mul_X_add P
    rw [h] at hP
    rw [map_sub]
    linear_combination divX_mul_X_add Q - hP
  · rintro ⟨a,e⟩
    ext i
    rw [coeff_divX,coeff_divX,←sub_eq_zero,←coeff_sub,e,coeff_C,ite_eq_right (Nat.succ_ne_zero _)]

theorem G_iff [Nontrivial R] (x : ℕ → R) (A B : Side) :
    G x A = G x B ↔ ∃ a : R, full x A-full x B=C a := by
  rw [G,G,(transform_injective x 1).eq_iff,divX_iff]

/-- On the curve x_i=Z^i the coefficient of Z^i is a label count. -/
def curve (i : ℕ) : Poly := X^i

lemma form_coeff (c : Row) (i : ℕ) :
    (form curve c).coeff i = (c.count i : ℚ) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons j c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,coeff_add,←form,ih,
      curve,coeff_X_pow,Multiset.count_cons]
    by_cases h : i=j <;> simp [h,add_comm]

lemma curve_injective : Function.Injective (form curve) := by
  intro c d h
  apply Multiset.ext'
  intro i
  apply Nat.cast_injective (R:=ℚ)
  rw [←form_coeff,←form_coeff,h]

theorem known_head (h : ℕ) : Function.Injective (F h curve) := by
  intro A B e
  exact Multiset.map_injective curve_injective ((F_iff h curve A B).mp e)

theorem split_difference {A B : Side} (e : G curve A = G curve B) (ne : A ≠ B) :
    ∃ a : Poly, a ≠ 0 ∧ full curve A-full curve B=C a := by
  obtain ⟨a,ha⟩ := (G_iff curve A B).mp e
  refine ⟨a,fun h => ne ?_,ha⟩
  rw [h,map_zero] at ha
  exact Multiset.map_injective curve_injective (product_injective (sub_eq_zero.mp ha))

end D7.RowRec
