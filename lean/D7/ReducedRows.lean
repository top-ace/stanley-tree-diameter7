import D7.OneRow

/-!
# Polynomial cancellation in the exceptional finite-pole test

Rows are multisets of positive integer labels. Cancelling their common
part divides out a cube from the cleared equation. The reduced lists
therefore have precisely the hypotheses of the pole-order argument.
-/

noncomputable section
open Polynomial Filter
namespace D7.Ratio
open Pole Low

abbrev Row := Multiset ℕ

def positive (p : Row) : Prop := ∀ i ∈ p, 0 < i

def poly (p : Row) : Poly :=
  ((p.map (Nat.cast : ℕ → ℚ)).map (fun a => X-C a)).prod

lemma monic (p : Row) : (poly p).Monic := monic_multisetProd_X_sub_C _

lemma degree (p : Row) : (poly p).natDegree=p.card := by
  rw [poly,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma distinct : Function.Injective poly := by
  intro p q he
  have e := congrArg Polynomial.roots he
  rw [poly,poly,roots_multiset_prod_X_sub_C,roots_multiset_prod_X_sub_C] at e
  exact Multiset.map_injective Nat.cast_injective e

lemma add_row (p q : Row) : poly (p+q) = poly p * poly q := by
  simp only [poly,Multiset.map_add,Multiset.prod_add]

lemma as_list (p : Row) : poly p = rootsOf p.toList := by
  have e (l : List ℕ) : poly (l:Row) = rootsOf l := by
    induction l with
    | nil => simp [poly,rootsOf]
    | cons a l ih =>
      rw [rootsOf,←ih]
      simp [poly]
  simpa using e p.toList

lemma regular_zero {p : Row} (hp : positive p) : eval 0 (poly p) ≠ 0 := by
  rw [as_list]
  simpa using away 0 p.toList (fun h => (lt_irrefl 0) (hp 0 (Multiset.mem_toList.mp h)))

lemma cancel_factor {l : ℚ} {P Q R : Poly} (hr : R≠0)
    (h : obstruction l (P*R) (Q*R)) : obstruction l P Q := by
  have e : W (P*R) (Q*R) = W P Q * (R*R) := by
    unfold W
    rw [derivative_mul,derivative_mul]
    ring
  unfold obstruction at *
  rw [e,derivative_mul,derivative_mul,derivative_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero 3 hr)
  linear_combination h

lemma incompatible {p q : Row} (hp : positive p) (hq : positive q)
    (he : p.card=q.card) (hne : p≠q) (l : ℕ) :
    ¬obstruction l (poly p) (poly q) := by
  intro bad
  have ep := Multiset.sub_add_inter p q
  have eq : q-p + p∩q = q := by rw [Multiset.inter_comm,Multiset.sub_add_inter]
  have cp := congrArg Multiset.card ep
  have cq := congrArg Multiset.card eq
  rw [Multiset.card_add] at cp cq
  have e1 : (p-q).card = (q-p).card := by omega
  have ne : (q-p).toList ≠ [] := by
    intro hem
    have hc : (q-p).card=0 := by
      simpa using congrArg List.length hem
    rw [Multiset.card_eq_zero.mp (e1.trans hc),zero_add] at ep
    rw [Multiset.card_eq_zero.mp hc,zero_add] at eq
    exact hne (ep.symm.trans eq)
  have sep : ∀ u ∈ (q-p).toList, u ∉ (p-q).toList := by
    intro u hu hv
    have a := Multiset.count_pos.mpr (Multiset.mem_toList.mp hu)
    have b := Multiset.count_pos.mpr (Multiset.mem_toList.mp hv)
    rw [Multiset.count_sub] at a b
    omega
  have left : ∀ u ∈ (p-q).toList, 0<u := fun u hu =>
    hp u (Multiset.mem_of_le (Multiset.sub_le_self p q) (Multiset.mem_toList.mp hu))
  have right : ∀ u ∈ (q-p).toList, 0<u := fun u hu =>
    hq u (Multiset.mem_of_le (Multiset.sub_le_self q p) (Multiset.mem_toList.mp hu))
  apply impossible l (p-q).toList (q-p).toList left right sep (by simpa using e1) ne
  rw [←as_list,←as_list]
  apply cancel_factor (monic (p∩q)).ne_zero
  rwa [←add_row,←add_row,ep,eq]

end D7.Ratio
