import D7.ZeroFlipPair

/-!
# The leading coefficient at Y = ∞

Besides the product of selected ordinary entries there is a correction
only at a side with no positive children. An empty effective side of
width one has identically zero correction and is treated as regular.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma count_bright_eq (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    countBright s t = countBright u v := by
  have h := congrArg Multiset.card (m.positive_types (aligned_centres e))
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using h

lemma pair_evaluation (x z a r : ℚ) (s t : Trunk.Side) :
    eval r (barPair (C x) (C z) (C a*(1-C z*X)) X s t) =
      barPair x z (a*(1-z*r)) r s t := by
  unfold barPair revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma flipped_bare_eq (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 0 < countBright s t) (x z a r : ℚ) (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    barPair x z (a*(1-z*r)) r s t = barPair x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := m.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  have hh := h.trans_eq (count_bright_eq m e)
  apply mul_left_cancel₀ hr
  rw [←hg,bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.left h,
    bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.right hh,exponent_total m,k]

theorem high_bare (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 0 < countBright s t) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    barPair x z a 0 s t = barPair x z a 0 u v := by
  have k : barPair (C x) (C z) (C a*(1-C z*X)) X s t =
      barPair (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [pair_evaluation,pair_evaluation]
    exact flipped_bare_eq m e h _ _ _ _ ha hr.ne'
  simpa only [pair_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

variable (x z a : ℚ)

lemma rev_one_zero (s : Trunk.Side) :
    revOne x z a 0 s = (((positive s).map fun p => x*z^p.1).prod *
      terminalMass x z (packet s)) * darkFactors x z a (zeroRows s) := by
  rw [revOne,flipped_base_zero,dark_selected_zero]

lemma effective_zero {s : Trunk.Side} (h : effective s = 0) :
    positive s = 0 ∧ direct s = 0 := by
  rw [effective,Nat.add_eq_zero_iff,Multiset.card_eq_zero,Multiset.card_eq_zero] at h
  exact h.symm

lemma rev_zero_zero {s : Trunk.Side} (h : effective s = 0) :
    revZero x z a 0 s = a^(zeroRows s).card := by
  obtain ⟨l,r⟩ := effective_zero h
  have k : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  simp [revZero,flippedBase,l,r,terminalProd,k,Multiset.map_const']

lemma flip_limit {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    flipped x z a 0 s =
      (if effective s = 0 then a^(zeroRows s).card else 0) + x*revOne x z a 0 s := by
  have e : flipped x z a 0 s =
      0^effective s * revZero x z a 0 s + x * revOne x z a 0 s := by
    rw [flipped,hs,pow_zero,revZero,revOne]
    ring
  rw [e]
  by_cases h : effective s = 0
  · rw [rev_zero_zero _ _ _ h,ite_eq_left h,h,pow_zero,one_mul]
  rw [ite_eq_right h,zero_pow h,zero_mul]

def adjustment {K : Type} [CommRing K] (a : K) (s : Trunk.Side) :=
  if positive s = 0 then
    (if effective s = 0 then a^(zeroRows s).card else 0) + a*(-1)^(zeroRows s).card
  else 0

lemma sum_adjustment (s : Trunk.Side) :
    (if effective s = 0 then a^(zeroRows s).card else 0) +
    a * (0:ℚ)^(positive s).card * reversedThird x z 0 s = adjustment a s := by
  by_cases h : positive s=0
  · simp [adjustment,h,third_empty x z h]
  have he : effective s ≠ 0 := fun e => h (effective_zero e).1
  simp [adjustment,h,he,zero_pow (mt Multiset.card_eq_zero.mp h)]

lemma pair_limit (hs : BarePair s t) (h : 2 ≤ countBright s t) :
    barPair x z a 0 s t =
      x*x*(revOne x z a 0 s * revOne x z a 0 t) +
      x*(revOne x z a 0 s * adjustment a t + adjustment a s * revOne x z a 0 t) := by
  obtain ⟨l,k,n⟩ := exponent_gaps h
  have e : (if effective s = 0 then a^(zeroRows s).card else 0) *
      (if effective t = 0 then a^(zeroRows t).card else 0) = 0 := by
    unfold effective
    split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega
  rw [barPair,zero_pow (by omega : effective s+(positive t).card-1 ≠ 0),
    zero_pow (by omega : (positive s).card+effective t-1 ≠ 0),
    zero_pow (by omega : (positive s).card+(positive t).card-1 ≠ 0),
    flip_limit _ _ _ hs.1, flip_limit _ _ _ hs.2,
    ← sum_adjustment x z a t,← sum_adjustment x z a s]
  linear_combination e

end D7.Zero
