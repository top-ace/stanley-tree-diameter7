import D7.StateSingularProbe

/-!
# A reciprocal polynomial for the singular row records

Put a = −1/k and let v = aY. For at least two positive children,
the surviving centre multiplier has degree one in Y. At k = 0 it
is Y−1. The remaining factors are ∏(1+kℓ)−Y^p.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def lens (c : Row) : Uni := (c.map fun i : ℕ => 1+X*C (i:ℚ)).prod
def disc (c : Row) : Bi := C (lens c)-X^c.card
def discs (l : Multiset Row) := (l.map disc).prod
def lockTerm (s : Side) : Bi :=
  (X-1) * C (1+X*C (resident s)) + C (X^2*C (singleLabels s:ℚ))

lemma reversed_zero (v : ℚ) (c : Row) : eval 0 (reversedTerm v c) = v^c.card := by
  simp [reversedTerm,eval_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma near_zero (a v : ℚ) (s t : Side) (h : 2 ≤ (positive t).card) :
    eval 0 (nearTest a v s t) = eval 0 (nearProduct a v t) *
      (((v-a)*(a-resident s) + (singleLabels s:ℚ))*residue a (direct t)) := by
  have hn : (positive t).card-1 ≠ 0 := by omega
  simp [nearTest,nearNum,hn]

lemma lens_eval (c : Row) {k a : ℚ} (ha : a*k = -1) :
    residue a c = a^c.card * eval k (lens c) := by
  induction c using Multiset.induction_on with
  | empty => simp [lens,residue]
  | cons i c ih =>
    rw [residue,Multiset.map_cons,Multiset.prod_cons,←residue,ih,lens,lens,
      Multiset.map_cons,Multiset.prod_cons,←lens,eval_mul,eval_add,eval_one,
      eval_mul,eval_X,eval_C,Multiset.card_cons,pow_succ]
    linear_combination -(i:ℚ)*a^c.card*eval k (lens c)*ha

lemma disc_eval (c : Row) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    eval 0 (C (residue a c)-reversedTerm (a*v) c) =
      a^c.card * atPair k v (disc c) := by
  have h (q : Uni) : atPair k v (C q) = eval k q := eval₂_C _ _
  have e : atPair k v X = v := eval₂_X _ _
  rw [eval_sub,eval_C,reversed_zero,lens_eval c ha,disc,_root_.map_sub,
    _root_.map_pow,h,e,mul_pow,mul_sub]

lemma discs_eval (t : Side) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    eval 0 (nearProduct a (a*v) t) =
      a^lightCount t * atPair k v (discs (unpadded t)) := by
  rw [nearProduct,eval_multiset_prod,Multiset.map_map]
  simp only [Function.comp_def,disc_eval _ ha,Multiset.prod_map_mul,
    product_powers,discs,map_multiset_prod,Multiset.map_map,unpadded,lightCount]

lemma lock_eval (s : Side) {k a : ℚ} (ha : a*k = -1) (v : ℚ) :
    (a*v-a)*(a-resident s)+(singleLabels s:ℚ) = a^2 * atPair k v (lockTerm s) := by
  have h (q : Uni) : atPair k v (C q) = eval k q := eval₂_C _ _
  have e : atPair k v X = v := eval₂_X _ _
  rw [lockTerm,_root_.map_add,_root_.map_mul,_root_.map_sub,_root_.map_one,e,
    h,h,eval_add,eval_one,eval_mul,eval_X,eval_C,eval_mul,eval_pow,eval_X,eval_C]
  linear_combination (-(a*v-a)*resident s + (1-a*k)*(singleLabels s:ℚ))*ha

variable {s t u w : Side}

lemma Singular.many_eq (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    discs (unpadded t)*lockTerm s = discs (unpadded w)*lockTerm u := by
  apply positive_ext
  intro k v hk hv
  let a := -k⁻¹
  have h : a*k = -1 := by simp [a,hk.ne']
  have ha : a < 0 := neg_neg_of_pos (inv_pos.mpr hk)
  have n' := n.trans_eq m.count
  have hv' : a*v ≠ a := by
    intro e
    have j := mul_left_cancel₀ ha.ne (e.trans (mul_one a).symm)
    exact hv.ne j.symm
  have e := congrArg (eval 0) (m.near (Multiset.card_pos.mp (by omega)) hv')
  rw [near_zero _ _ s t n,near_zero _ _ u w n',discs_eval t h,discs_eval w h,
    lock_eval s h,lock_eval u h,m.weight,m.active_direct (Multiset.card_pos.mp (by omega))] at e
  rw [_root_.map_mul,_root_.map_mul]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (lightCount w) ha.ne)
    (mul_ne_zero (pow_ne_zero 2 ha.ne) (residue_ne ha (direct w))))
  linear_combination e

end D7.State
