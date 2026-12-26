import D7.ZeroBareSoloRecover

/-!
# The graph conclusion with a nontrivial single star at two zero centres

Only the presentation of the first tree is classified. Its opposite
centre has a positive child, so the singleton boundary and the higher
cases exhaust the possibilities.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

theorem BareStar.recover (m : BareStar s t u v) :
    allChildren s t = allChildren u v := by
  by_cases h : 2 ≤ countBright s t
  · exact m.children_two h
  have ht := Multiset.card_pos.mpr m.opp.1
  obtain ⟨_,_,e⟩ := m.solo (by unfold countBright at *;omega)
  exact e.recover

theorem BareMatch.star_children (m : BareMatch s t u v) (hs : widths s ≠ 0) (ht : widths t=0) :
    allChildren s t=allChildren u v := by
  rcases m.orient_star hs ht with a|b
  · exact a.recover
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact b.recover

theorem bare_star_children (m : Trunk.Match s t u v) (p : BarePair s t)
    (n : nu s t=1) (hs : widths s ≠ 0 ∨ widths t ≠ 0) :
    allChildren s t=allChildren u v := by
  have k : BareMatch s t u v := ⟨m,p,(star_centre_count m n).mp p⟩
  have no : ¬(widths s≠0 ∧ widths t≠0) := by
    intro h
    have h2 := (nu_two s t).mpr ⟨p.1,p.2,h⟩
    omega
  rcases hs with l|r
  · exact k.star_children l (not_not.mp (fun h => no ⟨l,h⟩))
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact k.flip.star_children r (not_not.mp (fun h => no ⟨h,r⟩))

open SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_star_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Geometry.Presentation G 2) (a : BarePair p.s p.t)
    (n : nu p.s p.t=1) (hs : widths p.s ≠ 0 ∨ widths p.t ≠ 0) : Nonempty (G ≃g H) := by
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_star_children (observations hg hh hd e p q) a n hs

end D7.Zero
