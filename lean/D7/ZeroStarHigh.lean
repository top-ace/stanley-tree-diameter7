import D7.ZeroStarData

/-!
# Removing the third-state boundary contribution

For m positive star children and k positive neighbours of the other
centre the exceptional term has order m+k-1 in the reversed variable.
At order zero it is already given by the pooled terminal data.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z a : ℚ)

lemma Spoked.gap (e : Spoked s t u v) (h : 0<(positive s).card+effective t) :
    0<(positive u).card+effective v := by
  rw [←e.left_count]
  by_cases k : effective t=0
  · omega
  have hv := e.active k
  omega

lemma Spoked.high (e : Spoked s t u v) (h : 0<(positive s).card+effective t)
    (ha : (z-1)*a=1+x) :
    mixedReversal x z a 0 s t=mixedReversal x z a 0 u v := by
  have k : mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t =
      mixedReversal (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0<r at hr
    change eval r _=eval r _
    rw [mixed_evaluation,mixed_evaluation]
    let g := a*(r⁻¹-z)
    have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
      unfold g
      linear_combination (z-r⁻¹)*ha
    have hg : r*g = a*(1-z*r) := by
      unfold g
      rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr.ne']
      ring
    apply mul_left_cancel₀ hr.ne'
    rw [←hg,mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare e.lit h,
      mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare' e.lit' (e.gap h),
      exponent_total e.trees,e.trees.core _ _ _ _ _ he]
  simpa only [mixed_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

lemma star_rev_zero (t : Trunk.Side) :
    revZero x z a 0 t=((litKinds t).map fun p => x*z^p.2).prod *
      terminalProd x z (packetLabels t) * a^(zeroRows t).card := by
  have k : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  rw [revZero,flipped_base_zero,k,Multiset.map_const',Multiset.prod_replicate,
    litKinds,Multiset.map_map,terminalMass,packet_terminals]
  rfl

lemma star_rev_third (s : Trunk.Side) :
    reversedThird x z 0 s = thirdRoots x z s * (-1)^(zeroRows s).card := by
  rw [third_shape,thirdRoots,litKinds,Multiset.map_map,lowerLabels,←packet_terminals]
  unfold topLit
  rw [Multiset.prod_map_mul]
  rfl

lemma Spoked.passive_tips (e : Spoked s t u v) (hs : positive s=0) :
    packetLabels t=packetLabels v := by
  have k := e.packets
  rw [labels_passive hs,labels_passive (e.left_empty hs),e.tips] at k
  exact add_left_cancel k

lemma Spoked.passive_lower (e : Spoked s t u v) (ht : effective t=0) :
    lowerLabels s=lowerLabels u := by
  have k := e.packets
  obtain ⟨p,d⟩ := effective_zero ht
  obtain ⟨p',d'⟩ := effective_zero (e.right_empty ht)
  rw [labels_passive p,labels_passive p',d,d',add_zero,add_zero] at k
  have r (w : Trunk.Side) : packetLabels w=direct w+lowerLabels w := by
    simp [packetLabels,packet,lowerLabels]
  rw [r,r u,e.tips] at k
  exact add_left_cancel k

lemma Spoked.passive_inner (e : Spoked s t u v) (ht : effective t=0) :
    litKinds s=litKinds u := by
  have l := e.near
  rw [e.head ht] at l
  simpa using l

lemma Spoked.third (e : Spoked s t u v) (ht : effective t=0) :
    reversedThird x z 0 s=reversedThird x z 0 u := by
  rw [star_rev_third,star_rev_third,thirdRoots,thirdRoots,e.passive_inner ht,
    e.passive_lower ht,e.count]

lemma Spoked.effective_eq (e : Spoked s t u v) (hs : positive s=0) :
    effective t=effective v := by
  have k := e.near
  simp only [litKinds,hs,e.left_empty hs,Multiset.map_zero,Multiset.cons_zero,
    Multiset.singleton_inj] at k
  have hd : degree t=degree v := congrArg Prod.fst k
  rw [effective_degree,effective_degree,e.other_count] at hd
  exact add_right_cancel hd

def starBoundary (s t : Trunk.Side) :=
  (0:ℚ)^((positive s).card+effective t-1)*(reversedThird x z 0 s*revZero x z a 0 t)

lemma Spoked.boundary (e : Spoked s t u v) :
    starBoundary x z a s t=starBoundary x z a u v := by
  by_cases ht : effective t=0
  · rw [starBoundary,starBoundary,e.third x z ht,rev_zero_zero _ _ _ ht,
      rev_zero_zero _ _ _ (e.right_empty ht),e.left_count,ht,e.right_empty ht,e.other_count]
  by_cases hs : positive s=0
  · rw [starBoundary,starBoundary,third_empty _ _ hs,third_empty _ _ (e.left_empty hs),
      star_rev_zero,star_rev_zero,e.count,e.other_count,e.far,e.passive_tips hs,
      e.effective_eq hs,e.left_count]
  have hc := Multiset.card_pos.mpr hs
  have hv := e.active ht
  rw [starBoundary,starBoundary,zero_pow (by omega : (positive s).card+effective t-1≠0),
    ←e.left_count,zero_pow (by omega : (positive s).card+effective v-1≠0),zero_mul,zero_mul]

end D7.Zero
