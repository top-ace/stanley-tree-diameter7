import D7.ZeroSoloLayout

/-!
# Information preserved when orienting by the only positive child

Align by this child, even if this crosses the original zero forest
orientation. Both numbers of zero children and both numbers of direct
terminals remain aligned, and the reversed leading values are equal.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

structure SoloMatch (s t u v : Trunk.Side) : Prop where
  compare : Trunk.Match s t u v
  lhs : Solo s t
  rhs : Solo u v
  first : BarePair s t
  second : BarePair u v
  child : positive s=positive u
  width : widths s + widths t = widths u + widths v
  darkA : (zeroRows s).card = (zeroRows u).card
  darkB : (zeroRows t).card = (zeroRows v).card
  directA : (direct s).card = (direct u).card
  directB : (direct t).card = (direct v).card
  high : ∀ x z a : ℚ, (z-1)*a=1+x → barPair x z a 0 s t = barPair x z a 0 u v

variable {s t u v : Trunk.Side}

lemma bar_swap (x z a : ℚ) (s t : Trunk.Side) :
    barPair x z a 0 s t = barPair x z a 0 t s := by
  unfold barPair
  rw [add_comm (effective s) (positive t).card,
    add_comm (positive s).card (effective t),add_comm (positive s).card (positive t).card]
  ring

lemma solo_counts (hd : degree s = degree u) (hw : (widths s).card=(widths u).card)
    (hp : (positive s).card=(positive u).card) :
    (direct s).card=(direct u).card := by
  rw [direct_total,direct_total,hw,hp] at hd
  exact add_left_cancel hd

lemma Solo.aligned_match (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : SoloMatch s t u v := by
  have l := congrArg Multiset.card e.sizesA
  have r := congrArg Multiset.card e.sizesB
  refine ⟨m,a,b,e.left,e.right,a.equal b m e,congrArg₂ (·+·) e.sizesA e.sizesB,?_,?_,
    solo_counts e.headA l (a.one.trans b.one.symm),
    solo_counts e.headB r (by rw [a.other,b.other]),?_⟩
  · rwa [zero_widths,zero_widths] at l
  · rwa [zero_widths,zero_widths] at r
  exact high_bare m e (by rw [a.count];omega)

lemma Solo.cross_match (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) : SoloMatch s t u v := by
  have k := (a.cross_counts b m e).1
  have l := k.trans (congrArg Multiset.card e.sizesB)
  have r := k.symm.trans (congrArg Multiset.card e.sizesA)
  have f := a.cross_degree b m e hw
  refine ⟨m,a,b,e.left,e.right.symm,a.cross_equal b m e hw,?_,?_,?_,
    solo_counts (f.trans e.headB) l (a.one.trans b.one.symm),
    solo_counts (f.symm.trans e.headA) r (by rw [a.other,b.other]),?_⟩
  · rw [e.sizesA,e.sizesB,add_comm]
  · rwa [zero_widths,zero_widths] at l
  · rwa [zero_widths,zero_widths] at r
  intro x z w ha
  exact (high_bare (exchange_right m) e (by rw [a.count];omega) _ _ _ ha).trans
    (bar_swap _ _ _ _ _)

theorem solo_match (m : Trunk.Match s t u v) (n : nu s t=2) (a : Solo s t) (b : Solo u v) :
    SoloMatch s t u v := by
  rcases align_from_double m n with e|e
  · exact a.aligned_match b m e
  exact a.cross_match b m e ((nu_two s t).mp n).2.2.1

end D7.Zero
