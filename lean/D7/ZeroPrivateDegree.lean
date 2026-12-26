import D7.ZeroPrivateOrders

/-!
# Identifying the degree of the positive centre

When it has a positive child and at least one zero child, its branching
record is visible. The leading reversal fixes all zero-child rows and
hence the opposite centre degree, resolving a possible exchange of the
two branching records. In the other case use the size polynomial.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma Quiet.opposite_dark (e : Quiet s t u v) (ht : zeroRows t≠0) : zeroRows v≠0 := by
  intro h
  exact ht (Multiset.card_eq_zero.mp (by rw [e.counts,h];rfl))

lemma Quiet.degree_by_rows (e : Quiet s t u v) (h : zeroRows t=zeroRows v) :
    degree s=degree u := by
  have k := e.widths
  rw [Trunk.widths,Trunk.widths,h,←Multiset.singleton_add,←Multiset.singleton_add] at k
  exact Multiset.singleton_inj.mp (add_right_cancel k)

lemma marked_degree {s v : Trunk.Side} (a : State.matchedSide s v) (h : 2 ≤ (children s).card) :
    degree s=degree v := by
  rw [degree_eq,degree_eq,a.1,a.2 h]

lemma Quiet.branch_degree (e : Quiet s t u v) (ht : zeroRows t≠0) (hp : positive t≠0)
    (a : State.effective t≠0) (b : State.effective v≠0) : degree t=degree v := by
  have hm := Multiset.card_pos.mpr ht
  have hn := Multiset.card_pos.mpr hp
  have hw : 2≤(children t).card := by rw [zero_child_count,zero_widths];omega
  have hv : 2≤(children v).card := by
    rw [zero_child_count,zero_widths,←e.counts,←(e.child_counts ht a b).2]
    omega
  rcases branching_centres e.trees with ⟨_,k⟩|⟨l,r⟩
  · exact marked_degree k hw
  have d := e.degree_by_rows (e.regular_rows a b)
  exact (marked_degree r hw).trans (d.symm.trans (marked_degree l (hv.trans_eq l.1.symm)))

theorem Quiet.positive_degree (e : Quiet s t u v) (ht : zeroRows t≠0) : degree t=degree v := by
  by_cases h : 2 ≤ countBright s t
  · by_cases a : State.effective t≠0
    · have b := (e.effective h).mp a
      by_cases hp : positive t=0
      · have hv : positive v=0 := Multiset.card_eq_zero.mp
          ((e.child_counts ht a b).2.symm.trans (Multiset.card_eq_zero.mpr hp))
        exact e.no_opposite_degree ht hp hv
      exact e.branch_degree ht hp a b
    have l := not_not.mp a
    have r := not_not.mp (mt (e.effective h).mpr a)
    rw [effective_degree,effective_degree,l,r,e.counts]
  have hs := Multiset.card_pos.mpr e.active
  have hu := Multiset.card_pos.mpr e.symm.active
  have he := e.child_total
  unfold countBright at he h
  exact e.no_opposite_degree ht (Multiset.card_eq_zero.mp (by omega))
    (Multiset.card_eq_zero.mp (by omega))

lemma Quiet.head (e : Quiet s t u v) (ht : zeroRows t≠0) : centreType t=centreType v :=
  Prod.ext (e.positive_degree ht) (e.read ht).1

lemma Quiet.excess_eq (e : Quiet s t u v) (ht : zeroRows t≠0) {y z g : ℚ}
    (hy : 0<y) (hg : 0<g) (he : y+g=z*(1+g)) :
    (rateRatio y g (degree s)-1) * excessTypes y z s =
    (rateRatio y g (degree u)-1) * excessTypes y z u := by
  have k := e.visible_score y z g ht hy hg he
  rw [visibleScore,visibleScore,weightTerm,weightTerm,e.positive_degree ht,(e.read ht).1,
    allZero,allZero,e.widths] at k
  exact add_right_cancel k

end D7.Zero
