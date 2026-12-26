import D7.ZeroStarRoot

/-!
# Excluding a common crest at a positive centre of effective degree zero

At a real zero of the proposed crest, the absolute value of the
selected term is at most Z^b (1-t)^r, strictly smaller than the
unselected term t (1-t)^r. Only positivity of the centre label is used.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def markedPack (b : ℕ) (L : Multiset Row) : Bi :=
  (1+C X)^b * crests L + X^(rowTotal L+1)*(X+1)^L.card

def atShade (z t : ℝ) : Bi →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Rat.castHom ℝ) (z-1)) (-t)

lemma shade_X (z t : ℝ) : atShade z t X = -t := eval₂_X _ _

lemma shade_Z (z t : ℝ) : atShade z t (C X) = z-1 := (eval₂_C _ _).trans (eval₂_X _ _)

variable {z t : ℝ}

lemma shade_labels (ht : 0<t) (z : ℝ) (c : Row) :
    atShade z t (RowRec.product (powers c))=(-t)^c.card*shadeTerms z t c := by
  induction c using Multiset.induction_on with
  | empty => simp [RowRec.product,powers,shadeTerms]
  | cons i c ih =>
    rw [powers,Multiset.map_cons,←powers,RowRec.product_cons,_root_.map_mul,ih,
      _root_.map_add,shade_X,_root_.map_pow,_root_.map_add,_root_.map_one,_root_.map_pow,
      _root_.map_add,_root_.map_one,shade_Z,Multiset.card_cons,pow_succ,
      shadeTerms,shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    field_simp
    ring

lemma shade_crest (ht : 0<t) (z : ℝ) (c : Row) :
    atShade z t (crest c)=(-t)^c.card*shade z t c := by
  rw [crest,_root_.map_add,_root_.map_mul,_root_.map_pow,shade_X,_root_.map_add,shade_X,
    _root_.map_one,_root_.map_mul,shade_Z,shade_labels ht,shade]
  ring

lemma shade_crests (ht : 0<t) (z : ℝ) (L : Multiset Row) :
    atShade z t (crests L)=(-t)^(rowTotal L)*(L.map (shade z t)).prod := by
  induction L using Multiset.induction_on with
  | empty => simp [crests,rowTotal]
  | cons c L ih =>
    rw [crests,Multiset.map_cons,Multiset.prod_cons,←crests,_root_.map_mul,shade_crest ht,
      ih,rowTotal,rowTotal,Multiset.map_cons,Multiset.sum_cons,pow_add,Multiset.map_cons,
      Multiset.prod_cons]
    ring

lemma shade_rows (hz : 0<z) (ht : z<t) (hs : t<1/2) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) :
    |(L.map (shade z t)).prod| ≤ (1-t)^L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons c L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,abs_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul (shade_abs hz ht.le hs (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))) (abs_nonneg _) (by linarith)

lemma marked_shade (hz : 0<z) (ht : z<t) (hs : t<1/2) {L : Multiset Row}
    (h : ∀ c ∈ L, validRow c) {b : ℕ} (hb : b≠0) :
    atShade z t (markedPack b L)≠0 := by
  have hp := hz.trans ht
  have lt := (pow_le_of_le_one hz.le (by linarith) hb).trans_lt ht
  have he : z^b*(L.map (shade z t)).prod < t*(1-t)^L.card := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (shade_rows hz ht hs h)) (pow_nonneg hz.le b))
    exact mul_lt_mul_of_pos_right lt (pow_pos (by linarith) _)
  rw [markedPack,_root_.map_add,_root_.map_mul,_root_.map_pow,_root_.map_add,
    _root_.map_one,shade_Z,shade_crests hp,_root_.map_mul,_root_.map_pow,shade_X,
    _root_.map_pow,_root_.map_add,shade_X,_root_.map_one,add_sub_cancel,neg_add_eq_sub,pow_succ]
  convert mul_ne_zero (pow_ne_zero (rowTotal L) (neg_ne_zero.mpr hp.ne'))
    (sub_ne_zero.mpr he.ne) using 1
  ring

theorem crest_not_marked {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ d ∈ L, validRow d) {b : ℕ} (hb : b≠0) :
    ¬ crest c ∣ markedPack b L := by
  obtain ⟨z,t,hz,ht,hs,he⟩ := shade_root hc
  rintro ⟨q,hq⟩
  apply marked_shade hz ht hs h hb
  rw [hq,_root_.map_mul,shade_crest (hz.trans ht),he,mul_zero,zero_mul]

end D7.Zero
