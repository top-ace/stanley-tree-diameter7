import D7.FlatShared

/-! # Larger unbounded families for the finite-graph theorem -/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant)

def Admissible (s t : Side) :=
  Thin s t ∨
  (widths s=widths t ∧ (nonconstant (zeroRows s) ∨
    Circle.Shared (zeroRows s) (zeroRows t))) ∨
  (widths s≠widths t ∧
    (((zeroRows s).card≤(zeroRows t).card ∧ Low s t) ∨
      ((zeroRows t).card≤(zeroRows s).card ∧ Low t s)))

structure Extended (s t : Side) : Prop where
  branch : nu s t=2
  pure : positive s + positive t=0
  markA : Marked s
  markB : Marked t
  scope : Admissible s t

variable {s t u v : Side}

lemma shared_recovery (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (eq : widths s=widths t) (a : 0<(zeroRows s).card)
    (sh : Circle.Shared (zeroRows s) (zeroRows t)) : joint s t=joint u v := by
  by_cases irr : nonconstant (zeroRows s)
  · exact recover_equal m hs ht ⟨eq,irr⟩
  by_cases h : 2≤(zeroRows s).card
  · obtain ⟨p,hp,f⟩ := Circle.uniform_of a (widths_positive s) irr
    have b : Circle.Flat (zeroRows t) (zeroRows s).card p := eq.symm.trans f
    have c : Circle.Flat (zeroRows u) (zeroRows s).card p := m.leftW.symm.trans f
    have d : Circle.Flat (zeroRows v) (zeroRows s).card p := m.rightW.symm.trans b
    exact Circle.shared_flat f b c d h hp
      (Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1)
      (N_eq m hs ht) sh
  apply recover_thin m hs ht
  intro p
  have le := Multiset.count_le_card p (profile (joint s t))
  have b : (zeroRows s).card=(zeroRows t).card := by
    rw [←RowRec.profile_card,←RowRec.profile_card (zeroRows t)]
    exact congrArg Multiset.card eq
  apply le.trans
  rw [RowRec.profile_card,joint,Multiset.card_add]
  omega

lemma enough (m : Aligned s t u v) (h : Extended s t) : allChildren s t=allChildren u v := by
  have a := (nu_two s t).mp h.branch
  have b : 0<(zeroRows s).card := Multiset.card_pos.mpr (fun e => a.2.2.1 (by simp [widths,e]))
  have c : 0<(zeroRows t).card := Multiset.card_pos.mpr (fun e => a.2.2.2 (by simp [widths,e]))
  rcases h.scope with thin|⟨eq,r|r⟩|⟨ne,⟨le,lo⟩|⟨le,lo⟩⟩
  · exact apply_joint m (recover_thin m h.markA h.markB thin)
  · exact apply_joint m (recover_equal m h.markA h.markB ⟨eq,r⟩)
  · exact apply_joint m (shared_recovery m h.markA h.markB eq b r)
  · exact distinct_low m h.markA h.markB ne b le lo
  have e := distinct_low (reverse m) h.markB h.markA ne.symm c le lo
  exact (add_comm _ _).trans (e.trans (add_comm _ _))

theorem extended_match (m : Match s t u v) (h : Extended s t) :
    allChildren s t=allChildren u v := by
  rcases align m h.branch h.pure with e|e
  · exact enough e h
  exact (enough e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem extended (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (h : ∃ p : Geometry.Presentation G 2, Extended p.s p.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact extended_match (observations hg hh hd e p q) hp

end D7.Pure
