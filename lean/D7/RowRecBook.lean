import D7.RowRecScale

/-!
# Reading factors from the multiplicity list

Separate the distinguished size, the other moving sizes, and every
remaining copy. No disjointness between the two original profiles is
assumed. A spare factor can be the distinguished size itself.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def outside (L : Multiset ℕ) (S : Finset ℕ) := L.filter fun p => p∉S

lemma factor_subset (L : Multiset ℕ) (S : Finset ℕ) :
    base L=(∏ p ∈ S, lin p^L.count p)*base (outside L S) := by
  let K := S∪L.toFinset
  let T := K.filter (fun p => p∉S)
  have sub : S ⊆ K := Finset.subset_union_left
  have ht : ∀ p∈outside L S, p∈T := by
    intro p hp
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hm)),hn⟩
  have he := Finset.prod_filter_mul_prod_filter_not (s:=K) (fun p => p∈S) (fun p => lin p^L.count p)
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub] at he
  rw [base_on L K (fun _ hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp))),
    ←he,base_on _ T ht]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [outside,Multiset.count_filter,ite_eq_left (Finset.mem_filter.mp hp).2]

lemma outside_card (L : Multiset ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, L.count p)+(outside L S).card=L.card := by
  have hm : (∏ p ∈ S,lin p^L.count p).Monic :=
    monic_prod_of_monic _ _ (fun p _ => (monic_X_add_C (p:ℚ)).pow _)
  have h := congrArg natDegree (factor_subset L S)
  rw [hm.natDegree_mul (base_monic _),base_degree,base_degree,
    natDegree_prod_of_monic S (fun p => lin p^L.count p)
      (fun p _ => (monic_X_add_C (p:ℚ)).pow _)] at h
  simpa only [lin,natDegree_pow,natDegree_X_add_C,mul_one] using h.symm

def extra (B V : Side) (h p : ℕ) := outside (profile B) (insert p (remaining B V h p))

lemma extra_card (B V : Side) (h p : ℕ) : (extra B V h p).card=unused B V h p := by
  have hc := outside_card (profile B) (insert p (remaining B V h p))
  rw [Finset.sum_insert (by simp [remaining] : p∉remaining B V h p),←copies_sum,
    profile_card,←extra] at hc
  have := copies_total B V h p
  omega

lemma larger_base (B V : Side) (h p : ℕ) :
    base (profile B)=lin p^((profile B).count p)*
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q))*base (extra B V h p) := by
  rw [factor_subset (profile B) (insert p (remaining B V h p)),
    Finset.prod_insert (by simp [remaining] : p∉remaining B V h p)]
  rfl

lemma product_mark (S : Finset ℕ) (h p : ℕ) :
    (∏ q ∈ S, lin q^h)=lin p^(h*mark S p)*(∏ q ∈ S.erase p, lin q^h) := by
  by_cases hp : p ∈ S
  · rw [mark_mem.mpr hp,mul_one,Finset.mul_prod_erase _ (fun q => lin q^h) hp]
  · rw [mark_zero.mpr hp,mul_zero,pow_zero,one_mul,Finset.erase_eq_of_notMem hp]

variable {A B W V : Side} {h p : ℕ}

lemma Narrow.residual_formula (e : Narrow A B W V h p) :
    unusedPolynomial B V h=lin p^((profile B).count p-h*mark (movingSide B V h) p)*
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q-h))*base (extra B V h p) := by
  have hp : h*mark (movingSide B V h) p≤(profile B).count p := by
    by_cases hm : p∈movingSide B V h
    · rw [mark_mem.mpr hm,mul_one]; exact e.residual_cost _ hm
    · rw [mark_zero.mpr hm,mul_zero]; exact Nat.zero_le _
  have factors :
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q-h)) *
      (∏ q ∈ remaining B V h p, lin q^h) =
      (∏ q ∈ remaining B V h p, lin q^((profile B).count q)) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    rw [←pow_add,Nat.sub_add_cancel (e.residual_cost q (Finset.mem_of_mem_erase hq))]
  have hn : (∏ q ∈ movingSide B V h, lin q^h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (X_add_C_ne_zero _))
  apply mul_right_cancel₀ hn
  rw [e.unused_eq,larger_base B V h p,product_mark _ h p,←remaining]
  have ep : lin p^((profile B).count p-h*mark (movingSide B V h) p)*
      lin p^(h*mark (movingSide B V h) p)=lin p^((profile B).count p) := by
    rw [←pow_add,Nat.sub_add_cancel hp]
  rw [←factors,←ep]
  ring

lemma Narrow.distinguished_pos (e : Narrow A B W V h p) : 0<p :=
  e.data.positiveA _ (moving_mem.mp e.onLeft).1

lemma Narrow.remaining_pos (e : Narrow A B W V h p) {q : ℕ} (hq : q∈remaining B V h p) :
    0<q ∧ q≠p :=
  ⟨e.data.positiveB _ (moving_mem.mp (Finset.mem_erase.mp hq).2).1,(Finset.mem_erase.mp hq).1⟩

lemma empty_base {L : Multiset ℕ} (h : L.card=0) : base L=1 := by
  rw [Multiset.card_eq_zero.mp h]
  simp [base,product]

lemma Narrow.extra_one (e : Narrow A B W V h p)
    (len : (profile B).count p + unused B V h p=1) :
    ∃ q, 0<q ∧ lin p^((profile B).count p)*base (extra B V h p)=lin q := by
  by_cases hp : (profile B).count p=0
  · have hc : (extra B V h p).card=1 := by rw [extra_card]; omega
    obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp hc
    have hm : q∈extra B V h p := by rw [hq]; simp
    exact ⟨q,e.data.positiveB q (Multiset.mem_filter.mp hm).1,by
      rw [hp,pow_zero,one_mul,hq]; simp [base,product,lin]⟩
  · have hc : (extra B V h p).card=0 := by rw [extra_card]; omega
    exact ⟨p,e.distinguished_pos,by rw [show (profile B).count p=1 by omega,
      pow_one,empty_base hc,mul_one]⟩

end D7.RowRec
