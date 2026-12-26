import D7.StateMarks

/-!
# Inverting the unselected branch product

Coprime lifting separates each fixed size. After swapping the two
variables, the product at that size is a composition of a product
of linear polynomials with the power map Y ↦ Y^p.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def swapVariables : Bi →+* Bi := eval₂RingHom liftT (C X)

lemma swap_C (p : Uni) : swapVariables (C p) = liftT p := eval₂_C _ _
lemma swap_X : swapVariables X = C X := eval₂_X _ _

lemma swap_lift (p : Uni) : swapVariables (liftT p) = C p := by
  have e : swapVariables.comp liftT = C :=
    ringHom_ext' (RingHom.ext_rat _ _) (by rw [RingHom.comp_apply,lift_X,swap_X])
  exact DFunLike.congr_fun e p

lemma swap_response (L d : ℕ) (j : Tag) (h : j.2.card=d) :
    swapVariables (response L false j) = compRingHom (X^d) (1+X*C (mark L j)) := by
  have hx : compRingHom (X^d) X = (X^d : Bi) := X_comp
  have hc (p : Uni) : compRingHom (X^d) (C p) = C p := C_comp
  simp only [response,amplitude,Bool.false_eq_true,ite_false,one_mul,_root_.map_add,
    _root_.map_one,_root_.map_mul,swap_C,swap_lift,_root_.map_pow,lift_X,h,hx,hc]

lemma swap_group (L d : ℕ) {s : Multiset Tag} (hs : ∀ j ∈ s, j.2.card=d) :
    swapVariables (responseProd L false s) =
      compRingHom (X^d) (linearList (s.map (mark L))) := by
  rw [responseProd,map_multiset_prod,linearList,map_multiset_prod,
    Multiset.map_map,Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj => swap_response L d j (hs j hj))

lemma fixed_size_recover {L d : ℕ} (hL : 0 < L) (hd : 0 < d)
    {s t : Multiset Tag} (hs : ∀ j ∈ s, j.2.card=d) (ht : ∀ j ∈ t, j.2.card=d)
    (hc : s.card=t.card) (h : responseProd L false s = responseProd L false t) :
    s=t := by
  have e := congrArg swapVariables h
  rw [swap_group L d hs,swap_group L d ht] at e
  have hp : 0 < (X^d:Bi).natDegree := by rw [natDegree_X_pow]; exact hd
  have he := linearList_inj (by rw [Multiset.card_map,Multiset.card_map,hc]) (comp_inj _ hp e)
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at he
  apply Multiset.rel_eq.mp
  exact he.mono fun a ha b hb he => mark_inj hL ((hs a ha).trans (ht b hb).symm) he

lemma isolate_group {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    (h : responseProd L false s = responseProd L false t) (d : ℕ) :
    responseProd L false (atSize d s) = responseProd L false (atSize d t) := by
  have alo (l : Multiset Tag) : atSize d l ≤ l :=
    (Multiset.le_add_right _ (withoutSize d l)).trans_eq (size_parts _ _)
  have e := (size_types he d).1
  have base : eval 0 (responseProd L false (atSize d s)) =
      eval 0 (responseProd L false (atSize d t)) := by rw [response_base,response_base,e]
  have hc : IsCoprime (eval 0 (responseProd L false (atSize d s)))
      (eval 0 (responseProd L false (withoutSize d s))) := by
    rw [response_base,response_base]
    apply blocks_separate
    intro p hp q hq
    exact ⟨(admissible_sub hs (alo s) p hp).1,fun eq =>
      (Multiset.mem_filter.mp hq).2 (eq.symm.trans (Multiset.mem_filter.mp hp).2)⟩
  have eq (l : Multiset Tag) : responseProd L false (atSize d l) *
      responseProd L false (withoutSize d l) = responseProd L false l := by
    rw [←response_append,size_parts]
  apply sub_eq_zero.mp
  ext i : 2
  have hh := coprime_lift (n:=i+1)
    (bounded_resp _ _ (fun a ha => (admissible_sub hs (alo s) a ha).1))
    (bounded_resp _ _ (fun a ha => (admissible_sub ht (alo t) a ha).1)) base hc
    (u:=responseProd L false (withoutSize d s)) (v:=responseProd L false (withoutSize d t))
    (by rw [eq,eq,h,sub_self]; exact dvd_zero _)
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp hh.1 i (Nat.lt_succ_self _)

theorem response_recover {L : ℕ} (hL : 0 < L) {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    (h : responseProd L false s = responseProd L false t) : s=t := by
  apply Multiset.ext.mpr
  intro j
  by_cases hz : j.2.card=0
  · rw [Multiset.count_eq_zero.mpr (fun hj => (hs j hj).1.ne' hz),
      Multiset.count_eq_zero.mpr (fun hj => (ht j hj).1.ne' hz)]
  have a := isolate_group hs ht he h j.2.card
  have hc := congrArg Multiset.card (size_types he j.2.card).1
  rw [Multiset.card_map,Multiset.card_map] at hc
  have e := fixed_size_recover hL (Nat.pos_of_ne_zero hz)
    (fun _ hj => (Multiset.mem_filter.mp hj).2)
    (fun _ hj => (Multiset.mem_filter.mp hj).2) hc a
  simpa [atSize,Multiset.count_filter] using congrArg (Multiset.count j) e

end D7.State

