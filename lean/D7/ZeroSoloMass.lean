import D7.ZeroEdgeInputs

/-!
# Reading the leading mass without knowing the allocation of the roots

The comparison used below covers the singleton boundary after subtracting
its extra terms. It also permits one empty multiset of zero children.
Matching the total number of zero children and the positive root labels suffices; the
two centre weights need not yet be paired.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure MassPair (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  count : (zeroRows s).card + (zeroRows t).card = (zeroRows u).card + (zeroRows v).card
  roots : (positive s+positive t).map childType=(positive u+positive v).map childType
  mass : ∀ x z a : ℚ, x ≠ 0 → (z-1)*a=1+x → testMass x z a s t = testMass x z a u v

variable {s t u v : Trunk.Side}

lemma MassPair.scale (e : MassPair s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have h := e.count
  have k := congrArg Multiset.card e.compare.tips
  simp only [Multiset.card_add] at k
  unfold scaleCode
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card),←pow_add,←pow_add,
    ←pow_add,←pow_add,h]
  congr 2
  omega

lemma MassPair.root_code (e : MassPair s t u v) (z : ℚ) :
    rootCode z s * rootCode z t = rootCode z u * rootCode z v := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) e.roots
  simpa only [rootCode,Multiset.map_add,Multiset.prod_add,Multiset.map_map,Function.comp_def,
    childType] using k

lemma MassPair.coupled (e : MassPair s t u v) (hs : positive s ≠ 0) (hu : positive u ≠ 0)
    (ht : Passive t) (hv : Passive v) : coupledCode s t = coupledCode u v := by
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hn : 0 < rootCode (1+d) s := rational_prod_pos _ _ (by intros;positivity)
  have hr := e.root_code (1+d)
  simp only [rootCode,ht.empty,hv.empty,Multiset.map_zero,Multiset.prod_zero,mul_one] at hr
  change rootCode (1+d) s = rootCode (1+d) u at hr
  apply mul_left_cancel₀ hn.ne'
  rw [coupled_sample h0 hd hs ht,hr,coupled_sample h0 hd hu hv,
    e.scale,e.mass _ _ _ (inv_ne_zero h0.ne') he]

theorem MassPair.corrected (e : MassPair s t u v) (hs : positive s ≠ 0) (hu : positive u ≠ 0)
    (ht : Passive t) (hv : Passive v) (hw : widths s + widths t = widths u + widths v) :
    zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v ∧ direct t=direct v ∧
      packetLabels s=packetLabels u := by
  obtain ⟨ha,hp,he⟩ := active_extracted ht hv (e.coupled hs hu ht hv)
  have ha' : widths s = widths u := congrArg (Multiset.map Multiset.card) ha
  rw [ha'] at hw
  have hw' := add_left_cancel hw
  have hm := congrArg Multiset.card e.compare.tips
  simp only [Multiset.card_add,terminal_exponent,hp,ha,labels_passive ht.empty,
    labels_passive hv.empty] at hm
  have hl : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum hw'
  obtain ⟨hz,hk⟩ := passive_extracted he hw' (by omega)
  exact ⟨ha,hz,hk,hp⟩

lemma active_joint (s t : Trunk.Side) : activePart s * activePart t = codeTerms s t := by
  rw [activePart,activePart,rowPack,rowPack,codeTerms,crests,crests,crests,Multiset.map_add,
    Multiset.prod_add,powers,powers,powers,Multiset.map_add,RowRec.product_add,mul_mul_mul_comm]

lemma clean_sample {b d : ℚ} (hb : 0 < b) (hd : 0 < d) (h : CleanPair s t) :
    b⁻¹ * (rootCode (1+d) s * rootCode (1+d) t) * atPair d b (codeTerms s t) =
      (scaleCode d b s * scaleCode d b t) * testMass b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [←active_joint,_root_.map_mul,mul_assoc,mul_mul_mul_comm (rootCode _ s),
    selected_scale hb hd,selected_scale hb hd,testMass,h.1 _,h.2 _]
  ring

theorem MassPair.clean_rows (e : MassPair s t u v) (a : CleanPair s t) (b : CleanPair u v) :
    zeroRows s+zeroRows t=zeroRows u+zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d w hd hw
    have h0 := zero_lt_one.trans hw
    have he : (1+d-1)*((1+w⁻¹)/d) = 1+w⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) (mul_pos (hn s) (hn t))).ne'
    rw [clean_sample h0 hd a,e.root_code,clean_sample h0 hd b,
      e.scale,e.mass _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  exact le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)

end D7.Zero
