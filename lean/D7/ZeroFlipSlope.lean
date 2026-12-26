import D7.ZeroFlipRows

/-!
# The extra contribution when one centre has no positive children

In the two-variable encoding T = 1/x, D = z-1 the recorded polynomial
is a product with a correction. Near (T,D) = (-1,0) put T = D U - 1.
After removal of D from each crest, the initial polynomial of the
corrected part has degree one. The power of U of higher degree cancels
even if there are no direct terminals.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def rowTotal (L : Multiset Row) := (L.map Multiset.card).sum

def rowPack (L : Multiset Row) (a : Row) :=
  crests L * RowRec.product (powers a)

def extraCode (r m p : ℕ) : Bi :=
  (C X : Bi)^(r-1) * X^(m+r+p) * (X+1) * (-1)^r +
    if p=0 then X^(m+1) * (X+1)^r else 0

def passiveCode (L : Multiset Row) (a : Row) :=
  rowPack L a + extraCode L.card (rowTotal L) a.card

def shiftedT : Bi := X * C X - 1

def rotate : Bi →+* Bi := eval₂RingHom (Polynomial.mapRingHom C) shiftedT

lemma rotate_T : rotate X = shiftedT := eval₂_X _ _

lemma rotate_D : rotate (C X) = X := (eval₂_C _ _).trans (map_X C)

def slopeLabels (a : Row) := rotate (RowRec.product (powers a))

def slopeCrest (c : Row) := shiftedT^c.card * C X + slopeLabels c

def slopeCrests (L : Multiset Row) := (L.map slopeCrest).prod

def slopeExtra (r m p : ℕ) : Bi :=
  shiftedT^(m+r+p) * C X * (-1)^r +
    if p=0 then shiftedT^(m+1) * (C X)^r else 0

def slopePassive (L : Multiset Row) (a : Row) :=
  slopeCrests L * slopeLabels a + slopeExtra L.card (rowTotal L) a.card

lemma slope_shift : shiftedT + 1 = X * C X := sub_add_cancel _ _

lemma rotate_crest (c : Row) : rotate (crest c) = X * slopeCrest c := by
  rw [crest,_root_.map_add,_root_.map_mul,_root_.map_mul,_root_.map_pow,
    _root_.map_add,_root_.map_one,rotate_T,rotate_D,slope_shift,slopeCrest,slopeLabels]
  ring

lemma rotate_crests (L : Multiset Row) : rotate (crests L) = X^L.card * slopeCrests L := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,slopeCrests]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,← crests,_root_.map_mul,rotate_crest,
      ih,Multiset.card_cons,pow_succ]
    rw [slopeCrests,slopeCrests,Multiset.map_cons,Multiset.prod_cons]
    ring

lemma rotate_extra {r : ℕ} (hr : 0 < r) (m p : ℕ) :
    rotate (extraCode r m p) = X^r * slopeExtra r m p := by
  have e : (X:Bi)^(r-1) * X = X^r := by rw [←pow_succ,Nat.sub_add_cancel hr]
  unfold extraCode slopeExtra
  split_ifs <;>
    simp only [_root_.map_add,_root_.map_mul,_root_.map_neg,_root_.map_one,_root_.map_pow,
      _root_.map_zero,rotate_D,rotate_T,slope_shift,mul_pow] <;>
    linear_combination (shiftedT^(m+r+p) * C X * (-1)^r) * e

lemma rotate_passive {L : Multiset Row} (h : 0 < L.card) (a : Row) :
    rotate (passiveCode L a) = X^L.card * slopePassive L a := by
  rw [passiveCode,rowPack,_root_.map_add,_root_.map_mul,rotate_crests,rotate_extra h,
    slopePassive,slopeLabels,mul_add,mul_assoc]

lemma slope_labels_cons (i : ℕ) (a : Row) :
    slopeLabels (i ::ₘ a) = (shiftedT + (1+X)^i) * slopeLabels a := by
  rw [slopeLabels,powers,Multiset.map_cons,← powers,RowRec.product_cons,_root_.map_mul,
    _root_.map_add,rotate_T,_root_.map_pow,_root_.map_add,_root_.map_one,
    _root_.map_pow,_root_.map_add,_root_.map_one,rotate_D]
  rfl

lemma slope_T_zero : eval 0 shiftedT = -1 := by simp [shiftedT]

lemma slope_labels_zero {a : Row} (h : 0 < a.card) : eval 0 (slopeLabels a) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp h)
  obtain ⟨b,rfl⟩ := Multiset.exists_cons_of_mem hi
  simp [slope_labels_cons,slope_T_zero,eval_pow]

lemma slope_crest_zero {c : Row} (h : validRow c) :
    eval 0 (slopeCrest c) = (-1:Uni)^c.card * X := by
  rw [slopeCrest,eval_add,eval_mul,eval_pow,slope_T_zero,eval_C,slope_labels_zero h.1,add_zero]

lemma slope_crests_zero {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    eval 0 (slopeCrests L) = (-1:Uni)^(rowTotal L) * X^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp [slopeCrests,rowTotal]
  | cons c L ih =>
    have hc := h c (Multiset.mem_cons_self ..)
    rw [slopeCrests,Multiset.map_cons,Multiset.prod_cons,←slopeCrests,eval_mul,
      slope_crest_zero hc,ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)),
      rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,Multiset.card_cons,pow_succ]
    ring

lemma slope_passive_zero {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (a : Row) :
    eval 0 (slopePassive L a) = (-1:Uni)^(rowTotal L + a.card) * X := by
  have e : ((-1:Uni)^L.card)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];simp
  have q : (-1:Uni)^(rowTotal L+L.card+a.card) * X * (-1)^L.card =
      (-1:Uni)^(rowTotal L+a.card)*X := by
    simp only [pow_add]
    linear_combination (-1:Uni)^(rowTotal L) * (-1)^a.card * X * e
  rw [slopePassive,slopeExtra,eval_add,eval_mul,slope_crests_zero h,eval_add,eval_mul,
    eval_mul,eval_pow,slope_T_zero,eval_C,eval_pow,eval_neg,eval_one,q]
  by_cases ha : a=0
  · subst a
    simp [slopeLabels,RowRec.product,powers,eval_pow,slope_T_zero,pow_succ]
  rw [ite_eq_right (mt Multiset.card_eq_zero.mp ha),eval_zero,add_zero,
    slope_labels_zero (Multiset.card_pos.mpr ha),mul_zero,zero_add]

end D7.Zero
