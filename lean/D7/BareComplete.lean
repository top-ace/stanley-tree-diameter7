import D7.DoubleComplete
import D7.ZeroPairRecover

/-! # Both centres bare, without assumptions on the zero forest -/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

theorem bare_children (m : Match s t u v) (b : Zero.BarePair s t) :
    allChildren s t=allChildren u v := by
  rcases nu_cases s t with h|h|h
  · exact (((nu_zero s t).mp h).1.elim (· b.1) (· b.2)).elim
  · exact Zero.bare_one_children m b h
  exact double_children m h

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, Zero.BarePair p.s p.t) : Nonempty (G ≃g H) := by
  obtain ⟨p,b⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_children (observations hg hh hd e p q) b

end D7.Trunk
