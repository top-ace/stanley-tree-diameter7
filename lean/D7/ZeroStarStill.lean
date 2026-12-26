import D7.ZeroStarIsolates

/-!
# Reversal when the third entry has one extra order

The marked centre has only isolates, and the star has no positive
child. Retain an extra power of the reversed coordinate before taking
the difference. The entire opposite side is now fixed.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {K : Type} [CommRing K] (x z a r : K)

def stillWeight (t : Trunk.Side) :=
  revZero x z a r t + r*x*(z^leaves t*revOne x z a r t)

def stillPair (s t : Trunk.Side) :=
  r*(flipped x z a r s*flipped x z a r t) + a*reversedThird x z r s*stillWeight x z a r t

lemma still_reverse (y g : K) (h : r*y=1) (hs : leaves s=0) (hl : leaves t≠0)
    (hp : positive s=0) (ht : effective t=0) :
    stillPair x z (r*g) r s t =
      r^(exponent s+exponent t+2)*scaledCore (n:=2) x x y z g s t := by
  have k := (reversed_entries x z r y g h hs).2.2
  rw [hp,Multiset.card_zero,pow_zero,one_mul] at k
  obtain ⟨l,w⟩ := rev_lit_states x z r y g h t
  rw [ht,pow_zero,one_mul] at l
  rw [stillPair,stillWeight,k,l,w,←side_reverse x z r y g h,←side_reverse x z r y g h,
    core_join_three,no_third _ _ _ _ _ hl,pow_add,pow_add]
  linear_combination -(r^exponent s*r^exponent t*r*
    ((leftState x x y z g s+x*rightState x x y z g s) *
      (leftState x x y z g t+x*rightState x x y z g t) +
      g*upperThree x x y z g s 2 * leftState x x y z g t)) * h

lemma Spoked.still_right (e : Spoked s t u v) (ht : effective t=0) (eq : zeroRows t=zeroRows v) :
    stillPair x z a r u t=stillPair x z a r u v := by
  obtain ⟨p,d⟩ := effective_zero ht
  have hv := e.right_empty ht
  obtain ⟨p',d'⟩ := effective_zero hv
  have b : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  simp only [stillPair,stillWeight,flipped,flippedBase,revZero,revOne,ht,hv,p,d,p',d',b,eq]

variable (x z a r : ℚ)

lemma still_eval (s t : Trunk.Side) :
    eval r (stillPair (C x) (C z) (C a*(1-C z*X)) X s t) =
      stillPair x z (a*(1-z*r)) r s t := by
  unfold stillPair stillWeight revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma Spoked.still_identity (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) :
    stillPair (C x) (C z) (C a*(1-C z*X)) X s t =
    stillPair (C x) (C z) (C a*(1-C z*X)) X u t := by
  rw [e.still_right _ _ _ _ ht eq]
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro r hr
  change 0<r at hr
  change eval r _=eval r _
  rw [still_eval,still_eval]
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr.ne']
    ring
  rw [←hg,still_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare e.lit hp ht,
    still_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare' e.lit' (e.left_empty hp)
      (e.right_empty ht),exponent_total e.trees,e.trees.core _ _ _ _ _ he]

end D7.Zero
