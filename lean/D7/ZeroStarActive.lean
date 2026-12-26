import D7.ZeroStarHigh

/-!
# The leading product with a positive child at the star centre

If both centres have positive effective degree the product determines
the union by irreducibility. The divided factor then splits it.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma active_star_limit (hs : leaves s=0) (hp : positive s≠0) (x z a : ℚ) :
    mixedReversal x z a 0 s t =
      x^(countBright s t+1)*singleTest x z a s t + a*starBoundary x z a s t := by
  have he : effective s≠0 := fun k => hp (effective_zero k).1
  have h := Multiset.card_pos.mpr hp
  rw [mixedReversal,zero_pow h.ne',mul_zero,zero_mul,zero_mul,add_zero,starBoundary,
    flip_limit _ _ _ hs,ite_eq_right he,zero_add,lit_limit,selected_factor,selected_factor,
    singleTest,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*single_scale x a t

theorem Spoked.test (e : Spoked s t u v) (hp : positive s≠0)
    (x z a : ℚ) (hx : x≠0) (ha : (z-1)*a=1+x) :
    singleTest x z a s t=singleTest x z a u v := by
  have hu : positive u≠0 := fun h => hp (e.reverse.left_empty h)
  have h := e.high x z a (Nat.add_pos_left (Multiset.card_pos.mpr hp) _) ha
  have k : countBright s t=countBright u v := by rw [countBright,countBright,e.left_count,e.right_count]
  rw [active_star_limit e.bare hp,active_star_limit e.bare' hu,k,e.boundary] at h
  exact mul_left_cancel₀ (pow_ne_zero _ hx) (add_right_cancel h)

theorem Spoked.regular (e : Spoked s t u v) (hp : positive s≠0) (ht : effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) hl).ne'
    rw [single_code_sample hd h0 ht,e.total_root,single_code_sample hd h0 (e.active ht),e.scales,
      e.test hp _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  exact e.split (le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm))

end D7.Zero
