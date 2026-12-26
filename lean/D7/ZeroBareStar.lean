import D7.ZeroBareMass

/-!
# Recognizing the distinguished leaf of a single zero star

The centre of the star is written first. The other centre must have a
positive child. In the clean case the zero rows are read before deciding
which leaf is a centre. With a correction, the opposite terminal list
determines the missing width sum and hence the distinguished weight.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure BareStar (s t u v : Trunk.Side) : Prop extends BareMatch s t u v where
  long : widths s ≠ 0
  short : widths t = 0
  long' : widths u ≠ 0
  short' : widths v = 0
  head : degree s=degree u
  spokes : degree t ::ₘ widths s = degree v ::ₘ widths u

variable {s t u v : Trunk.Side}

lemma empty_width_lit (h : Alive s) (e : widths s=0) : positive s ≠ 0 := by
  have k := Multiset.card_pos.mpr h
  rw [zero_child_count,e,Multiset.card_zero,zero_add] at k
  exact Multiset.card_pos.mp k

lemma bare_star_case (a : BarePair s t) (hs : widths s≠0) (ht : widths t=0) :
    configuration s t = .single 0 (degree s) (degree t ::ₘ widths s) := by
  simp [configuration,a.1,a.2,twoHeads,hs,ht]

lemma BareMatch.star (m : BareMatch s t u v) (hs : widths s≠0) (ht : widths t=0)
    (hu : widths u≠0) (hv : widths v=0) : BareStar s t u v := by
  have h := m.compare.weighted
  rw [bare_star_case m.first hs ht,bare_star_case m.second hu hv,same] at h
  rcases h.2 with ⟨a,b⟩|⟨a,_⟩
  · exact ⟨m,hs,ht,hu,hv,a,b⟩
  have k := congrArg Multiset.card a
  rw [Multiset.card_cons,Multiset.card_singleton] at k
  exact (hs (Multiset.card_eq_zero.mp (by omega))).elim

lemma BareMatch.orient_star (m : BareMatch s t u v) (hs : widths s≠0) (ht : widths t=0) :
    BareStar s t u v ∨ BareStar s t v u := by
  have n : nu s t=1 := by rw [nu,bare_star_case m.first hs ht,matching]
  have n' := m.compare.nu_eq.symm.trans n
  have h : (widths s).card+(widths t).card=(widths u).card+(widths v).card := by
    simpa only [zero_widths] using m.dark
  rw [ht,Multiset.card_zero,add_zero] at h
  by_cases hu : widths u=0
  · have hv : widths v≠0 := by
      intro hv
      rw [hu,hv,Multiset.card_zero,add_zero] at h
      exact hs (Multiset.card_eq_zero.mp h)
    have k : BareMatch s t v u := ⟨exchange_right m.compare,m.first,m.second.symm⟩
    exact .inr (k.star hs ht hv hu)
  have hv : widths v=0 := by
    by_contra hv
    have h2 := (nu_two u v).mpr ⟨m.second.1,m.second.2,hu,hv⟩
    omega
  exact .inl (m.star hs ht hu hv)

lemma BareStar.counts (m : BareStar s t u v) :
    (widths s).card = (widths u).card := by
  have k := congrArg Multiset.card m.spokes
  rw [Multiset.card_cons,Multiset.card_cons] at k
  omega

lemma BareStar.align_of_weight (m : BareStar s t u v) (h : degree t=degree v) :
    Aligned s t u v := by
  have k := m.spokes
  rw [h,Multiset.cons_inj_right] at k
  exact ⟨m.first,m.second,m.head,h,k,m.short.trans m.short'.symm⟩

lemma BareStar.align_of_row (m : BareStar s t u v) (h : zeroRows s=zeroRows u) :
    Aligned s t u v := by
  have k := m.spokes
  rw [widths,widths,h,←Multiset.singleton_add,←Multiset.singleton_add] at k
  exact m.align_of_weight (Multiset.singleton_inj.mp (add_right_cancel k))

lemma BareStar.opp (m : BareStar s t u v) : positive t ≠ 0 ∧ positive v ≠ 0 :=
  ⟨empty_width_lit m.compare.right m.short,empty_width_lit m.compare.right' m.short'⟩

lemma BareStar.passive_direct (m : BareStar s t u v) (hs : positive s=0) (hu : positive u=0) :
    (direct s).card=(direct u).card := solo_counts m.head m.counts (by rw [hs,hu])

lemma BareStar.weight_from_packets (m : BareStar s t u v) (hs : positive s=0)
    (hu : positive u=0) (h : packetLabels t=packetLabels v) : degree t=degree v := by
  have hm := congrArg Multiset.card m.compare.tips
  simp only [Multiset.card_add,terminal_exponent,labels_passive hs,labels_passive hu,
    m.passive_direct hs hu,State.width_empty m.short,State.width_empty m.short',h] at hm
  have hd : (widths s).sum=(widths u).sum := by
    change rowTotal (zeroRows s)=rowTotal (zeroRows u)
    omega
  have k := congrArg Multiset.sum m.spokes
  rw [Multiset.sum_cons,Multiset.sum_cons,hd] at k
  exact add_right_cancel k

theorem BareStar.rows (m : BareStar s t u v) (h : 2 ≤ countBright s t) : zeroRows s=zeroRows u := by
  by_cases hs : CleanSide s
  · have l : CleanPair s t := ⟨hs,clean_lit m.opp.1⟩
    have eq := (m.mass_pair h).clean_rows l (m.clean h l)
    simpa only [State.width_empty m.short,State.width_empty m.short',add_zero] using eq
  have hu : ¬CleanSide u := by
    intro k
    exact hs (m.symm.clean (h.trans_eq m.count) ⟨k,clean_lit m.opp.2⟩).1
  have ps := unclean_passive m.long hs
  have pu := unclean_passive m.long' hu
  have ht : 2 ≤ countBright t s := by rwa [countBright,add_comm]
  have c := m.flip.mass_pair ht
  have he := c.coupled m.opp.1 m.opp.2 ps pu
  obtain ⟨_,hp,_⟩ := active_extracted ps pu he
  have e := m.align_of_weight (m.weight_from_packets ps.empty pu.empty hp)
  exact (c.corrected m.opp.1 m.opp.2 ps pu (congrArg₂ (·+·) e.sizesB e.sizesA)).2.1

end D7.Zero
