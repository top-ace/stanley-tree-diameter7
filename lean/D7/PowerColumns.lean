import D7.RowProjection
import D7.RankBudget

/-!
# Recovering type-by-label incidence by descending degree

When the inner vertices have no original leaf neighbours, an ordinary
edge records the size p of a row and one of its labels, as an unordered
pair. The missing direction is supplied by the first p-1 reciprocal
power sums and the cardinality of the row.
-/

noncomputable section
open Polynomial
namespace D7.Inc
open RowRec

def node (i : ℕ) := -reciprocal i
def power (c : Row) (k : ℕ) := moment (c.map node) k

lemma monic_size (c : Row) : (N c).natDegree=c.card := by
  apply le_antisymm
  · exact (natDegree_sub_le _ _).trans (by simp [monicRow_degree])
  by_cases h : c.card=0
  · omega
  apply le_natDegree_of_ne_zero
  rw [N_top c (Nat.pos_of_ne_zero h) rfl]
  exact one_ne_zero

lemma reversed (c : Row) (k : ℕ) (h : k≤c.card) :
    (elementary (c.map node)).coeff k=(monicRow c).coeff (c.card-k) := by
  induction c using Multiset.induction_on generalizing k with
  | empty =>
    have : k=0 := by simpa using h
    subst k
    simp [monicRow,elementary]
  | cons i c ih =>
    rw [Multiset.card_cons] at h ⊢
    rw [Multiset.map_cons,elementary_cons,Lock.add_label]
    cases k with
    | zero =>
      have e := (monicRow_monic (i ::ₘ c)).coeff_natDegree
      rw [monicRow_degree,Multiset.card_cons,Lock.add_label] at e
      rw [Nat.sub_zero,e,←elementary_cons,elementary_zero]
    | succ k =>
      rw [Nat.add_sub_add_right,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,
        coeff_X_mul,sub_mul,coeff_sub,coeff_C_mul,ih k (by omega),node]
      by_cases t : k=c.card
      · subst k
        have q := coeff_eq_zero_of_natDegree_lt (p:=elementary (c.map node))
          (show (elementary (c.map node)).natDegree<c.card+1 from
            (elementary_bound _).trans_lt (by simp))
        rw [q,Nat.sub_self,coeff_X_mul_zero]
        ring
      rw [ih _ (by omega),show c.card-k=c.card-(k+1)+1 by omega,coeff_X_mul]
      ring

lemma low_power {c d : Row} (h : N c=N d) {k : ℕ} (hk : k<c.card) :
    power c k=power d k := by
  have hs : c.card=d.card := by rw [←monic_size,h,monic_size]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases e : k=0
    · subst k
      simp [power,moment,hs]
    have hz := newton_first (L:=c.map node) (M:=d.map node) (Nat.pos_of_ne_zero e)
      (fun j _ hj => ih j hj (hj.trans hk))
    have hh := congrArg (fun q : Poly => q.coeff (c.card-k)) h
    simp only [N,coeff_sub,coeff_C,ite_eq_right (by omega : c.card-k≠0),sub_zero] at hh
    rw [reversed _ _ hk.le,reversed _ _ (by omega),←hs,hh,sub_self,mul_zero] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by norm_num)))

lemma group_monic {A B : Side} (h : A.map N=B.map N) (p : ℕ) :
    (group A p).map N=(group B p).map N := by
  have e := congrArg (Multiset.filter fun f : Poly => p=f.natDegree) h
  simpa only [Multiset.filter_map,Function.comp_def,monic_size,group] using e

lemma group_card_eq {A B : Side} (h : A.map N=B.map N) (p : ℕ) :
    (group A p).card=(group B p).card := by
  simpa only [Multiset.card_map] using congrArg Multiset.card (group_monic h p)

lemma power_add (c d : Row) (k : ℕ) : power (c+d) k=power c k+power d k := by
  simp [power,moment]

lemma power_union {A B : Side} (h : A.map N=B.map N) (p k : ℕ) (hk : k<p) :
    power (group A p).sum k=power (group B p).sum k := by
  have e := group_monic h p
  have hp (a : Row) (ha : a ∈ group A p) := (Multiset.mem_filter.mp ha).2
  suffices ∀ U V : Side, U.map N=V.map N → (∀ a ∈ U, p=a.card) →
      power U.sum k=power V.sum k from this _ _ e hp
  intro U V he
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at he
  induction he with
  | zero => exact fun _ => rfl
  | @cons a b U V eq _ ih =>
    intro hc
    have h₀ := hc a (Multiset.mem_cons_self ..)
    rw [Multiset.sum_cons,Multiset.sum_cons,power_add,power_add,low_power eq
      (show k<a.card by omega),ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))]

end D7.Inc
