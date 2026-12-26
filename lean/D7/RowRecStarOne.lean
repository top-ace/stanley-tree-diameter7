import D7.RowRecStarGroups

/-!
# Structural information for a single zero edge

At a single spoke, its complete list of labels together with those
of the zero centre is known. The rows of the other side are already
known individually by the marked rising product.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree widths leaves zeroRows positive direct centreType childType)
open State (effective)

structure OneSpoke (s t u v : Trunk.Side) : Prop extends StarData s t u v where
  edge : (zeroRows s).card=1

variable {s t u v : Trunk.Side}

def lowerTips (s : Trunk.Side) := ((positive s).map Prod.snd).sum

def outerTips (s t : Trunk.Side) := lowerTips s + (direct t + lowerTips t)

lemma OneSpoke.right (e : OneSpoke s t u v) : (zeroRows u).card=1 := e.count.symm.trans e.edge

lemma OneSpoke.reverse (e : OneSpoke s t u v) : OneSpoke u v s t := ⟨e.reversed,e.right⟩

lemma OneSpoke.spoke_eq (e : OneSpoke s t u v) : spoke s=spoke u := by
  have h := e.spokes
  rwa [one_width e.edge,one_width e.right,Multiset.singleton_inj] at h

lemma star_effective (s : Trunk.Side) : degree s=effective s+(zeroRows s).card := by
  rw [Trunk.direct_total,Trunk.zero_widths,effective]
  omega

lemma OneSpoke.effective_eq (e : OneSpoke s t u v) : effective s=effective u := by
  have h := e.radius
  rw [star_effective,star_effective,e.count] at h
  exact add_right_cancel h

lemma OneSpoke.direct_count (e : OneSpoke s t u v) : (direct s).card=(direct u).card := by
  have h := congrArg Multiset.card e.bare_labels
  rw [bareLabels,bareLabels,Multiset.card_add,Multiset.card_add] at h
  exact add_right_cancel (h.trans (congrArg ((direct u).card+·) e.spoke_eq.symm))

lemma OneSpoke.other (e : OneSpoke s t u v) : zeroRows t=zeroRows v := by
  by_cases ht : zeroRows t=0
  · exact ht.trans (e.no_other ht).symm
  have h := star_single_factor e.toOne e.edge e.right
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)] at h
  exact formal_known _ h

lemma outer_tips (s t : Trunk.Side) :
    Trunk.terminals s+Trunk.terminals t=bareLabels s + (zeroRows t).sum + outerTips s t := by
  rw [Trunk.terminals,Trunk.terminals,State.tip_split,State.tip_split]
  unfold outerTips lowerTips bareLabels
  ac_rfl

lemma OneSpoke.outer (e : OneSpoke s t u v) : outerTips s t=outerTips u v := by
  have h := e.trees.tips
  rw [outer_tips,outer_tips,e.bare_labels,e.other] at h
  exact add_left_cancel h

lemma OneSpoke.completed (e : OneSpoke s t u v) (h : direct s=direct u) :
    Single.Prepared s t u v := by
  refine ⟨?_,e.other,h,e.near,e.far,e.mark⟩
  have k := e.bare_labels
  rw [bareLabels,bareLabels,h] at k
  rw [one_row e.edge,one_row e.right,oneRow,oneRow,add_left_cancel k]

end D7.RowRec
