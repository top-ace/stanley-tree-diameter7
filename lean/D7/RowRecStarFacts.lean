import D7.RowRecPairEnd
import D7.SingleData
import D7.PeelLink

/-!
# A single bare centre with at least one zero child

The weighted forest already aligns the star except for a one-edge
ambiguity. In that ambiguity the other centre is the only positive
inner vertex and carries all isolates.
-/

noncomputable section
namespace D7.RowRec
open Trunk (leaves widths degree zeroRows positive direct childType centreType)

structure StarData (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  present : zeroRows s≠0
  radius : degree s=degree u
  spokes : widths s=widths u
  isolates : widths t=widths v

variable {s t u v : Trunk.Side}

lemma marked_inner (e : Single.One s t u v) :
    centreType t ::ₘ ((positive s+positive t).map childType)=
      centreType v ::ₘ ((positive u+positive v).map childType) := by
  have h := congrArg (Multiset.filter fun a : Trunk.Kind => a.2≠0) e.trees.interior
  have tip (a : Trunk.Side) : (centreType a).2=leaves a := rfl
  simpa [Trunk.inner,Trunk.centres,Trunk.allChildren,Trunk.positive_types,tip,
    e.bare,e.bare',e.lit,e.lit'] using h

lemma star_factors (e : Single.One s t u v) :
    G labels (zeroRows s)*F (leaves t) labels (zeroRows t) =
      G labels (zeroRows u)*F (leaves v) labels (zeroRows v) := by
  have c : Hub.bareCount s t=Hub.bareCount u v := by
    simp [Hub.bareCount,Hub.nullity,e.bare,e.bare',e.lit,e.lit']
  simpa [Hub.first,e.bare,e.bare',e.lit,e.lit'] using Hub.leading_product labels e.trees c

lemma star_single_factor (e : Single.One s t u v)
    (hs : (zeroRows s).card=1) (hu : (zeroRows u).card=1) :
    F (leaves t) labels (zeroRows t)=F (leaves v) labels (zeroRows v) := by
  have p := star_factors e
  rw [←D7.Zero.singleton_G hs hu] at p
  exact mul_left_cancel₀ (G_nonzero (by omega)) p

lemma StarData.reversed (e : StarData s t u v) : StarData u v s t := by
  have card := congrArg Multiset.card e.spokes
  rw [Trunk.zero_widths,Trunk.zero_widths] at card
  exact ⟨e.toOne.symm,Multiset.card_pos.mp ((Multiset.card_pos.mpr e.present).trans_eq card),
    e.radius.symm,e.spokes.symm,e.isolates.symm⟩

lemma StarData.count (e : StarData s t u v) : (zeroRows s).card=(zeroRows u).card := by
  simpa only [Trunk.zero_widths] using congrArg Multiset.card e.spokes

lemma StarData.other_count (e : StarData s t u v) : (zeroRows t).card=(zeroRows v).card := by
  simpa only [Trunk.zero_widths] using congrArg Multiset.card e.isolates

structure OppositeTips (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  star : widths s={degree u}
  otherStar : widths u={degree s}
  unmatched : degree s≠degree u
  heads : centreType t=centreType v
  same : zeroRows t=zeroRows v
  nonempty : widths t≠0
  first : positive s=0
  second : positive t=0
  third : positive u=0
  fourth : positive v=0
  tips : direct t=0
  tips' : direct v=0

lemma star_alternatives (e : Single.One s t u v) (hs : zeroRows s≠0) :
    StarData s t u v ∨ OppositeTips s t u v := by
  have h := e.trees.weighted
  have w : widths s≠0 := by simpa [widths] using hs
  simp only [Trunk.configuration,Trunk.onlyStar,e.bare,e.bare',e.lit,e.lit',w,
    ite_true,ite_false] at h
  by_cases m : widths u=0
  · rw [ite_eq_left m] at h
    change False at h
    exact h.elim
  rw [ite_eq_right m,D7.Zero.same] at h
  obtain ⟨ti,k⟩ := h
  rcases k with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨e,hs,a,b,ti⟩
  by_cases same : degree s=degree u
  · exact .inl ⟨e,hs,same,by rw [a,b,same],ti⟩
  have q : D7.Zero.OneZeroEdge s t (.lateral s t (degree u)) := .left e.bare a e.lit
  have r : D7.Zero.OneZeroEdge u v (.lateral u v (degree s)) := .left e.bare' b e.lit'
  have ex := (D7.Zero.edge_orient e.trees q r (Multiset.cons_swap _ _ 0)
    (congrArg Multiset.sum ti)).2 (by simp [D7.Zero.central])
  obtain ⟨⟨n,p,o,l⟩,_,p',o',l'⟩ := ex.resolve_left same
  have z := marked_inner e
  rw [p,o,p',o',zero_add,Multiset.map_zero,Multiset.cons_zero,Multiset.cons_zero,
    Multiset.singleton_inj] at z
  have cf := star_single_factor e
    (by rw [←Trunk.zero_widths,a,Multiset.card_singleton])
    (by rw [←Trunk.zero_widths,b,Multiset.card_singleton])
  rw [show leaves t=leaves v from congrArg Prod.snd z] at cf
  exact .inr ⟨e,a,b,same,z,formal_known _ cf,n,p,o,p',o',l,l'⟩

end D7.RowRec
