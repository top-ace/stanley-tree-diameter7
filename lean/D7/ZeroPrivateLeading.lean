import D7.ZeroPrivateFlip

/-!
# Detecting an empty effective degree before any reorientation

For at least two positive children in total, divide the leading
coefficient by the common power of x. At x = 0 only an opposite
centre having no direct terminal and no positive child can survive.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma mixed_evaluation (x z a r : ℚ) (s t : Trunk.Side) :
    eval r (mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t) =
      mixedReversal x z (a*(1-z*r)) r s t := by
  unfold mixedReversal revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma Quiet.reversed (e : Quiet s t u v) (x z a r : ℚ)
    (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    mixedReversal x z (a*(1-z*r)) r s t = mixedReversal x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := e.trees.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  apply mul_left_cancel₀ hr
  rw [←hg,mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.bare e.lit e.lead_sizes.2,
    mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.bare' e.lit' e.symm.lead_sizes.2,
    exponent_total e.trees,k]

lemma Quiet.high (e : Quiet s t u v) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    mixedReversal x z a 0 s t = mixedReversal x z a 0 u v := by
  have k : mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t =
      mixedReversal (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [mixed_evaluation,mixed_evaluation]
    exact e.reversed _ _ _ _ ha hr.ne'
  simpa only [mixed_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

variable {K : Type} [CommRing K]

def singleCorrection (a : K) (t : Trunk.Side) :=
  if effective t=0 then a^(zeroRows t).card else 0

def singleTest (x z a : K) (s t : Trunk.Side) :=
  selectedMass x z a s * (singleCorrection a t + x*z^leaves t * selectedMass x z a t)

lemma lit_limit (x z a : ℚ) (t : Trunk.Side) :
    flipped x z a 0 t = singleCorrection a t + x*z^leaves t*revOne x z a 0 t := by
  have e : flipped x z a 0 t = 0^effective t * revZero x z a 0 t + x*z^leaves t*revOne x z a 0 t := by
    rw [flipped,revZero,revOne]
    ring
  rw [e,singleCorrection]
  by_cases h : effective t=0
  · rw [rev_zero_zero _ _ _ h,ite_eq_left h,h,pow_zero,one_mul]
  rw [ite_eq_right h,zero_pow h,zero_mul]

lemma single_scale (x a : ℚ) (t : Trunk.Side) :
    x^(positive t).card * singleCorrection a t = singleCorrection a t := by
  by_cases h : effective t=0
  · rw [(effective_zero h).1,Multiset.card_zero,pow_zero,one_mul]
  simp [singleCorrection,h]

lemma Quiet.large_limit (e : Quiet s t u v) (h : 2≤countBright s t ∨ effective t≠0) (x z a : ℚ) :
    mixedReversal x z a 0 s t = x^(countBright s t+1)*singleTest x z a s t := by
  have hp := e.lead_sizes.1
  have he : effective s≠0 := by unfold effective;omega
  have hg : 1<(positive s).card+effective t := by
    rcases h with h|h
    · unfold countBright at h
      unfold effective
      omega
    omega
  rw [mixedReversal,zero_pow (by omega : (positive s).card+effective t-1≠0),
    zero_pow hp.ne',zero_mul,mul_zero,zero_mul,zero_mul,zero_add,mul_zero,add_zero,
    flip_limit _ _ _ e.bare,ite_eq_right he,zero_add,lit_limit,selected_factor,selected_factor,
    singleTest,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*single_scale x a t

lemma Quiet.test (e : Quiet s t u v) (h : 2≤countBright s t ∨ (effective t≠0 ∧ effective v≠0))
    (x z a : ℚ)
    (hx : x≠0) (ha : (z-1)*a=1+x) :
    singleTest x z a s t = singleTest x z a u v := by
  have k := e.high x z a ha
  rw [e.large_limit (h.imp_right And.left),
    e.symm.large_limit (h.imp (fun k => k.trans_eq e.child_total) And.right),e.child_total] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

end D7.Zero
