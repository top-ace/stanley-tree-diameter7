import D7.LawFinal
import D7.CoreDistinct
import D7.RowRecSame

/-! # A complete comparison when the two zero sides differ -/
noncomputable section
open SimpleGraph
namespace D7.Seat
open Trunk Deck

variable {s t u v : Side}

theorem asymmetric (e : RowRec.MixedData s t u v) (h : zeroRows s≠zeroRows t) :
    bright s=bright u ∧ bright t=bright v := by
  by_cases k : distinct s t
  · exact different e k
  exact e.equal_bright Arc.plain Arc.common h (not_not.mp k)

theorem asymmetric_pool (e : RowRec.MixedData s t u v) (h : zeroRows s≠zeroRows t) :
    allChildren s t=allChildren u v := by
  obtain ⟨l,r⟩ := asymmetric e h
  exact child_eq e.left e.right (by rw [all,all,l,r])

theorem asymmetric_children (m : Match s t u v) (n : nu s t=2) (h : zeroRows s≠zeroRows t) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · exact asymmetric_pool e h
  exact (asymmetric_pool e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}

theorem asymmetric_graph (hg : G.IsTree) (hk : K.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G K)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ zeroRows p.s≠zeroRows p.t) :
    Nonempty (G ≃g K) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hk ((Distance.diameter hg hk e).symm.trans hd)).2
  rw [graph_criterion hg hk hd e,childPool_eq p,childPool_eq q]
  exact asymmetric_children (observations hg hk hd e p q) n z

end D7.Seat
