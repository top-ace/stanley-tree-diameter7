import D7.ZeroStarSlope

/-!
# The terminal sum from the first nontrivial reversed coefficient

The remaining difference of terminal sums is multiplied by a unit
at x = 0. The other term contains the difference of the selected
row products and hence starts one order later.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z a : ℚ)

lemma still_weight_base (ht : effective t=0) :
    (stillWeight (C x) (C z) (C a*(1-C z*X)) X t).coeff 0 = a^(zeroRows t).card := by
  rw [coeff_zero_eq_eval_zero,stillWeight,eval_add,eval_mul,eval_mul,eval_X,
    zero_mul,zero_mul,add_zero,←rev_zero_zero x z a ht]
  unfold revZero flippedBase flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma still_flip_base (s : Trunk.Side) :
    (flipPoly x z a s).coeff 0=flipped x z a 0 s := by
  rw [coeff_zero_eq_eval_zero,eval_flip,mul_zero,sub_zero,mul_one]

lemma still_selected (hp : positive s=0) :
    revOne x z a 0 s=terminalProd x z (direct s)*darkFactors x z a (zeroRows s) := by
  rw [rev_one_zero,terminalMass,packet_terminals,←packetLabels,labels_passive hp,
    hp,Multiset.map_zero,Multiset.prod_zero,one_mul]

lemma Spoked.still_change (e : Spoked s t u v) (hp : positive s=0) :
    flipped x z a 0 s-flipped x z a 0 u =
      x*terminalProd x z (direct s)*(darkFactors x z a (zeroRows s)-darkFactors x z a (zeroRows u)) := by
  have w : effective s=effective u := by rw [effective,effective,e.left_count,e.tips]
  rw [flip_limit _ _ _ e.bare,flip_limit _ _ _ e.bare',still_selected _ _ _ hp,
    still_selected _ _ _ (e.left_empty hp),e.tips,w,e.count]
  ring

lemma Spoked.still_zero (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) :
    X*((flipPoly x z a s-flipPoly x z a u)*flipPoly x z a t) +
      (C a*(1-C z*X))*(reversedThird (C x) (C z) X s-reversedThird (C x) (C z) X u)*
        stillWeight (C x) (C z) (C a*(1-C z*X)) X t = 0 := by
  have h := e.still_identity x z a hp ht eq ha
  unfold stillPair at h
  unfold flipPoly
  linear_combination h

theorem Spoked.still_point (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) (hx : x≠0) :
    terminalProd x z (direct s)*(darkFactors x z a (zeroRows s)-darkFactors x z a (zeroRows u))*
      (a^(zeroRows t).card+x*z^leaves t*darkFactors x z a (zeroRows t)) =
    (a*(-1)^(zeroRows s).card*a^(zeroRows t).card)*
      (termSum x z (zeroRows s)-termSum x z (zeroRows u)) := by
  have k := congrArg (fun p : R => p.coeff 1) (e.still_zero x z a hp ht eq ha)
  obtain ⟨l,r⟩ := e.third_change x z hp
  have w : (C a*(1-C z*X)).coeff 0=a := by simp [coeff_zero_eq_eval_zero]
  rw [coeff_add,coeff_X_mul,zero_product_coeff,coeff_sub,still_flip_base,still_flip_base,
    still_flip_base,one_product_coeff,zero_product_coeff,one_product_coeff,l,r,w,
    still_weight_base x z a ht,coeff_zero,e.still_change x z a hp,
    lit_limit,singleCorrection,ite_eq_left ht,empty_selected _ _ _ ht] at k
  apply mul_left_cancel₀ hx
  linear_combination k

end D7.Zero
