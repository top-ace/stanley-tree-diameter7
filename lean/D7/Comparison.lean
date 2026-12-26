import D7.LiveSides
import D7.StateTypes

/-!
# Comparing two height-three halves on each tree

The finite-graph entry point supplies all structural side conditions
and equates the three-state evaluations, including on singular fibres.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk
open Geometry Graph Edges Cuts

structure Match (s t u w : Side) : Prop where
  left : Alive s
  right : Alive t
  left' : Alive u
  right' : Alive w
  cuts : cutTable (n:=2) s t=cutTable (n:=2) u w

variable {s t u w : Side} (m : Match s t u w)

theorem Match.symm (m : Match s t u w) : Match u w s t :=
  ⟨m.left',m.right',m.left,m.right,m.cuts.symm⟩

theorem Match.types (m : Match s t u w) : TypesAgree s t u w :=
  State.types_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts

theorem Match.core (m : Match s t u w) {K : Type} [CommRing K] [IsDomain K]
    (x v y z g : K) (he : y * (1+v) + g = z * (1+x+g)) :
    State.scaledCore (n:=2) x v y z g s t = State.scaledCore (n:=2) x v y z g u w :=
  State.scaledCore_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts x v y z g he

def inner (s t : Side) := centres s t + (allChildren s t).map childType

theorem Match.interior (m : Match s t u w) : inner s t=inner u w :=
  residual_eq m.left m.right m.left' m.right' m.types

theorem Match.tips (m : Match s t u w) : terminals s + terminals t = terminals u + terminals w :=
  terminals_eq m.left m.right m.left' m.right' m.types

theorem Match.count (m : Match s t u w) : (allChildren s t).card=(allChildren u w).card := by
  simpa [inner,centres] using congrArg Multiset.card m.interior

theorem Match.pool (m : Match s t u w) : s+t=u+w ↔ allChildren s t=allChildren u w :=
  pool_iff_children m.left m.right m.left' m.right' m.types

theorem Match.alignment (m : Match s t u w)
    (h : allChildren s t=allChildren u w) : s=u ∧ t=w ∨ s=w ∧ t=u :=
  diameter_seven_allocation s t u w (m.pool.mpr h) m.cuts

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

def OrdinaryCSFEq (G : SimpleGraph V) (H : SimpleGraph W) := EqualChromatic G H

theorem observations (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Presentation G 2) (q : Presentation H 2) :
    Match p.s p.t q.s q.t := by
  have dh := (Distance.diameter hg hh e).symm.trans hd
  obtain ⟨s,t⟩ := both_alive hg hd p
  obtain ⟨u,w⟩ := both_alive hh dh q
  exact ⟨s,t,u,w,compared_cuts hg hh e p q⟩

def childPool (G : SimpleGraph V) := childData (Geometry.pool G 2)

theorem childPool_eq (p : Presentation G 2) : childPool G=allChildren p.s p.t := by
  unfold childPool
  rw [pool_eq p]
  exact (all_eq p.s p.t).symm

theorem graph_criterion (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) :
    Nonempty (G ≃g H) ↔ childPool G=childPool H := by
  obtain ⟨dh,_,_,criterion⟩ := Distance.diameter_seven_reduction hg hh hd e
  obtain ⟨p⟩ := (diameter_seven hg hd).2
  obtain ⟨q⟩ := (diameter_seven hh dh).2
  rw [criterion,pool_eq p,pool_eq q,childPool_eq p,childPool_eq q]
  exact (observations hg hh hd e p q).pool

theorem lift (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H)
    (solve : ∀ (p : Presentation G 2) (q : Presentation H 2),
      Match p.s p.t q.s q.t → allChildren p.s p.t=allChildren q.s q.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p⟩ := (diameter_seven hg hd).2
  obtain ⟨q⟩ := (diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact solve p q (observations hg hh hd e p q)

end D7.Trunk
