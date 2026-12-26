import D7.ZeroFlipSample

/-!
# Recognition of the two parts of a corrected highest coefficient

The orientation used for extracting the highest coefficient need not
be the orientation of the weighted forest. The shared scales and the
positive-root power remain invariant without this compatibility.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma combined_widths (m : Trunk.Match s t u v) (n : nu s t=2) :
    widths s + widths t = widths u + widths v := by
  rcases m.double n with ⟨_,_,a,b⟩|⟨_,_,a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

lemma bright_count (m : Trunk.Match s t u v) (n : nu s t=2) :
    countBright s t = countBright u v := by
  have h := congrArg Multiset.card (m.double_types n)
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using h

lemma scale_pair (m : Trunk.Match s t u v) (n : nu s t=2) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have h := congrArg Multiset.card (combined_widths m n)
  simp only [Multiset.card_add,zero_widths] at h
  have k := congrArg Multiset.card m.tips
  simp only [Multiset.card_add] at k
  unfold scaleCode
  rw [mul_mul_mul_comm,mul_mul_mul_comm (d^(zeroRows u).card),←pow_add,←pow_add,
    ←pow_add,←pow_add,h]
  congr 2
  omega

lemma test_mass_swap (x z a : ℚ) (s t : Trunk.Side) :
    testMass x z a s t = testMass x z a t s := by
  unfold testMass
  ring

lemma general_mass (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (x z a : ℚ) (hx : x ≠ 0) (ha : (z-1)*a=1+x) :
    testMass x z a s t = testMass x z a u v := by
  rcases align_from_double m n with e|e
  · exact mass_equation m e h _ _ _ hx ha
  exact (mass_equation (exchange_right m) e h _ _ _ hx ha).trans (test_mass_swap _ _ _ _ _)

lemma root_one (m : Trunk.Match s t u v) (n : nu s t=2)
    (ht : Passive t) (hv : Passive v) (z : ℚ) :
    rootCode z s = rootCode z u := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) (m.double_types n)
  simpa only [rootCode,ht.empty,hv.empty,add_zero,Multiset.map_map,Function.comp_def,childType] using k

lemma other_active {t : Trunk.Side} (h : 2 ≤ countBright s t) (ht : Passive t) : positive s ≠ 0 := by
  intro hs
  simp [countBright,hs,ht.empty] at h

theorem coupled_code_eq (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) : coupledCode s t = coupledCode u v := by
  have hs := other_active h ht
  have hu := other_active (h.trans_eq (bright_count m n)) hv
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have hn : 0 < rootCode (1+d) s := rational_prod_pos _ _ (by intros;positivity)
  apply mul_left_cancel₀ hn.ne'
  rw [coupled_sample h0 hd hs ht,root_one m n ht hv,coupled_sample h0 hd hu hv,
    scale_pair m n,general_mass m n h _ _ _ (inv_ne_zero h0.ne') he]

theorem coupled_recover (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) :
    zeroRows s = zeroRows u ∧ zeroRows t = zeroRows v ∧ direct t = direct v ∧
      packetLabels s = packetLabels u := by
  obtain ⟨ha,hp,he⟩ := active_extracted ht hv (coupled_code_eq m n h ht hv)
  have hw := combined_widths m n
  have hs : widths s = widths u := congrArg (Multiset.map Multiset.card) ha
  rw [hs] at hw
  have hw' := add_left_cancel hw
  have hm := congrArg Multiset.card m.tips
  simp only [Multiset.card_add,terminal_exponent,hp,ha,labels_passive ht.empty,
    labels_passive hv.empty] at hm
  have hl : rowTotal (zeroRows t) = rowTotal (zeroRows v) := congrArg Multiset.sum hw'
  obtain ⟨hz,hk⟩ := passive_extracted he hw' (by omega)
  exact ⟨ha,hz,hk,hp⟩

end D7.Zero
