import D7.CoreAsymmetric
import D7.RowRecPairEnd

/-!
# The full zero-double-star case

The incidence and allocation information, including its orientation,
is obtained from the original comparison. No multiplicity, activity,
reciprocal-sum or distribution restriction is placed on the input.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

lemma double_mixed (e : RowRec.MixedData s t u v) : allChildren s t=allChildren u v := by
  by_cases h : zeroRows s=zeroRows t
  · exact e.same_children h
  exact Seat.asymmetric_pool e h

theorem double_children (m : Match s t u v) (n : nu s t=2) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact Seat.distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · exact double_mixed e
  exact (double_mixed e).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem double_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2) : Nonempty (G ≃g H) := by
  obtain ⟨p,n⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact double_children (observations hg hh hd e p q) n

end D7.Trunk
