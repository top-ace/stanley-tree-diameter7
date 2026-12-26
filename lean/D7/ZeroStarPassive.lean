import D7.ZeroStarMarked

/-!
# A star with no positive child and an effective opposite centre

Only the star factor acquires a correction. It is the same correction
as in a double star, so the separation of ordinary crests and linear
factors applies without needing to know the identity of the other
centre when there are no isolates.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma passive_star_limit (hs : leaves s=0) (hp : positive s=0) (ht : effective t≠0)
    (x z a : ℚ) :
    mixedReversal x z a 0 s t =
      x^((positive t).card+1)*(z^leaves t*selectedMass x z a t) *
        (x*selectedMass x z a s+adjustment a s) + a*starBoundary x z a s t := by
  rw [mixedReversal,flip_limit _ _ _ hs,lit_limit,singleCorrection,ite_eq_right ht,
    zero_add,selected_factor,selected_factor,←sum_adjustment x z a s,
    starBoundary,pow_succ,hp,Multiset.card_zero,pow_zero]
  ring

lemma passive_star_sample {d b : ℚ} (hd : 0<d) (hb : 0<b) (hs : Passive s) (t : Trunk.Side) :
    totalRootCode (1+d) s t * atPair d b (coupledCode t s) =
      b*(scaleCode d b s * scaleCode d b t) *
        ((1+d)^leaves t*selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) t) *
        (b⁻¹*selectedMass b⁻¹ (1+d) ((1+b⁻¹)/d) s+adjustment ((1+b⁻¹)/d) s) := by
  have h : rootCode (1+d) s=1 := by simp [rootCode,hs.empty]
  rw [totalRootCode,h,one_mul,coupledCode,_root_.map_mul,mul_assoc,←mul_assoc (rootCode _ t),
    selected_scale hb hd,passive_scale hb hd hs]
  ring

theorem Spoked.passive (e : Spoked s t u v) (hp : positive s=0) (ht : effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  have hu := e.left_empty hp
  have hv := e.active ht
  have ps : Passive s := ⟨hp,Multiset.card_pos.mpr e.present,.inl e.many⟩
  have pu : Passive u := ⟨hu,Multiset.card_pos.mpr e.reverse.present,.inl e.reverse.many⟩
  have eq : coupledCode t s=coupledCode v u := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have ha : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    have k := e.high _ _ _ (by omega) ha
    rw [passive_star_limit e.bare hp ht,passive_star_limit e.bare' hu hv,
      e.boundary,e.right_count,mul_assoc ((b⁻¹)^_),mul_assoc ((b⁻¹)^_)] at k
    have z := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero h0.ne')) (add_right_cancel k)
    apply mul_left_cancel₀ hl.ne'
    rw [passive_star_sample hd h0 ps,e.total_root,passive_star_sample hd h0 pu,e.scales,
      mul_assoc (b*_),mul_assoc (b*_),z]
  obtain ⟨a,_,l⟩ := active_extracted ps pu eq
  exact ⟨(passive_extracted l e.spokes (congrArg Multiset.card e.tips)).1,a⟩

theorem Spoked.nonempty (e : Spoked s t u v) (h : positive s≠0 ∨ effective t≠0) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v := by
  by_cases hs : positive s=0
  · exact e.passive hs (h.resolve_left (not_not.mpr hs))
  by_cases ht : effective t=0
  · exact e.marked hs ht
  exact e.regular hs ht

end D7.Zero
