import D7.ZeroFlipInvariant

/-!
# All double stars with at least two positive children

Neither the allocation of the positive children nor the standing of
a centre with a single neighbour is assumed. If the correction is
visible it identifies the two sides separately. Otherwise the initial
form gives the full zero-row union and the branching hints give the
direct labels.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def MixedTotals (s t u v : Trunk.Side) : Prop :=
  zeroRows s + zeroRows t = zeroRows u + zeroRows v ∧
    direct s + direct t = direct u + direct v

lemma mixed_totals_swap_right (e : MixedTotals s t v u) : MixedTotals s t u v := by
  rw [MixedTotals,add_comm (zeroRows u),add_comm (direct u)]
  exact e

lemma mixed_totals_swap_left (e : MixedTotals t s u v) : MixedTotals s t u v := by
  rw [MixedTotals,add_comm (zeroRows s),add_comm (direct s)]
  exact e

lemma unclean_passive (hw : widths s ≠ 0) (hs : ¬ CleanSide s) : Passive s := by
  have he := not_not.mp (mt clean_lit hs)
  have hc := Multiset.card_pos.mpr hw
  rw [zero_widths] at hc
  refine ⟨he,hc,?_⟩
  by_cases hd : direct s = 0
  · left
    by_contra! h
    have eq : (zeroRows s).card = 1 := by omega
    apply hs
    intro a
    simp [adjustment,he,effective,hd,eq]
  exact .inr hd

lemma passive_pair (n : nu s t=2) (hs : ¬CleanPair s t) : Passive s ∨ Passive t := by
  obtain ⟨_,_,l,r⟩ := (nu_two s t).mp n
  by_cases h : CleanSide s
  · exact .inr (unclean_passive r (fun ht => hs ⟨h,ht⟩))
  exact .inl (unclean_passive l h)

lemma regular_pair (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (hp : CleanPair s t) :
    CleanPair u v ∧ zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  rcases align_from_double m n with e|e
  · exact ⟨clean_transfer m e h hp,clean_zero_rows m e h hp⟩
  rw [add_comm (zeroRows u)]
  exact ⟨(clean_transfer (exchange_right m) e h hp).symm,
    clean_zero_rows (exchange_right m) e h hp⟩

lemma clean_marked (hw : widths s ≠ 0) (hs : CleanSide s) (h : ¬2 ≤ (children s).card) :
    direct s = 0 := by
  have hp := Multiset.card_pos.mpr hw
  rw [zero_child_count] at h
  have he : positive s = 0 := Multiset.card_eq_zero.mp (by omega)
  by_contra hd
  have hf : effective s ≠ 0 := by simp [effective,he,hd]
  have e := hs 1
  rw [adjustment,ite_eq_left he,ite_eq_right hf,zero_add,one_mul] at e
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) e

lemma clean_direct (hw : widths s ≠ 0) (hx : widths u ≠ 0) (hs : CleanSide s)
    (hu : CleanSide u) (he : matchedSide s u) : direct s = direct u := by
  by_cases h : 2 ≤ (children s).card
  · exact he.2 h
  rw [clean_marked hw hs h,clean_marked hx hu (by rwa [←he.1])]

lemma regular_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (hp : CleanPair s t) : MixedTotals s t u v := by
  obtain ⟨hk,e⟩ := regular_pair m n h hp
  obtain ⟨_,_,hs,ht⟩ := (nu_two s t).mp n
  obtain ⟨_,_,hu,hv⟩ := (nu_two u v).mp (m.nu_eq.symm.trans n)
  refine ⟨e,?_⟩
  rcases branching_centres m with ⟨a,b⟩|⟨a,b⟩
  · rw [clean_direct hs hu hp.1 hk.1 a,clean_direct ht hv hp.2 hk.2 b]
  rw [clean_direct hs hv hp.1 hk.2 a,clean_direct ht hu hp.2 hk.1 b,add_comm]

lemma active_branching (h : 2 ≤ countBright s t) (ht : Passive t) : 2 ≤ (children s).card := by
  rw [countBright,ht.empty,Multiset.card_zero] at h
  rw [zero_child_count]
  omega

lemma passive_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hv : Passive v) : MixedTotals s t u v := by
  obtain ⟨a,b,d,_⟩ := coupled_recover m n h ht hv
  have hs := active_branching h ht
  have hu := active_branching (h.trans_eq (bright_count m n)) hv
  refine ⟨congrArg₂ (·+·) a b,?_⟩
  rcases branching_centres m with ⟨l,r⟩|⟨l,r⟩
  · rw [l.2 hs,d]
  rw [l.2 hs,r.2 (by rwa [r.1]),add_comm]

lemma corrected_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t)
    (ht : Passive t) (hk : Passive u ∨ Passive v) : MixedTotals s t u v := by
  rcases hk with hu|hv
  · exact mixed_totals_swap_right (passive_totals (exchange_right m) n h ht hu)
  exact passive_totals m n h ht hv

theorem mixed_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 2 ≤ countBright s t) :
    MixedTotals s t u v := by
  by_cases hc : CleanPair s t
  · exact regular_totals m n h hc
  have n' := m.nu_eq.symm.trans n
  have hk : ¬CleanPair u v := fun k =>
    hc (regular_pair m.symm n' (h.trans_eq (bright_count m n)) k).1
  have hv := passive_pair n' hk
  rcases passive_pair n hc with hs|ht
  · have h' : 2 ≤ countBright t s := by rwa [countBright,add_comm]
    exact mixed_totals_swap_left (corrected_totals (exchange_left m)
      ((exchange_left m).nu_eq.trans n') h' hs hv)
  exact corrected_totals m n h ht hv

end D7.Zero
