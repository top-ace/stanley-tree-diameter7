import D7.SinglePrepared
import D7.RowRecStarPrepared
import D7.BareComplete

/-!
# Recovery whenever some centre has no original leaf

Both possible orientations of the comparison are deduced from the
cut table. The distinction between a single spoke and a wider star
has already been resolved in the comparison data.
-/
noncomputable section
open SimpleGraph
namespace D7.Trunk

variable {s t u v : Side}

theorem one_oriented (o : Single.One s t u v) : allChildren s t=allChildren u v := by
  by_cases h : zeroRows s=0
  · exact Single.isolated_children o h
  exact Single.prepared_children o (RowRec.star_prepared o h)

theorem one_left (m : Match s t u v) (hs : leaves s=0) (ht : leaves t≠0) :
    allChildren s t=allChildren u v := by
  rcases State.centre_status m with ⟨a,b⟩|⟨a,b⟩
  · exact one_oriented ⟨m,hs,ht,a.mp hs,fun h => ht (b.mpr h)⟩
  exact (one_oriented ⟨Zero.exchange_right m,hs,ht,a.mp hs,fun h => ht (b.mpr h)⟩).trans
    (add_comm _ _)

theorem some_bare (m : Match s t u v) (h : leaves s=0 ∨ leaves t=0) :
    allChildren s t=allChildren u v := by
  by_cases hs : leaves s=0
  · by_cases ht : leaves t=0
    · exact bare_children m ⟨hs,ht⟩
    exact one_left m hs ht
  exact (add_comm _ _).trans (one_left (Zero.exchange_left m) (h.resolve_left hs) hs)

lemma positive_matching_bare (h : 0<nu s t) : leaves s=0 ∨ leaves t=0 := by
  by_contra! a
  exact h.ne' ((nu_zero s t).mpr ⟨.inl a.1,fun k => (a.1 k).elim,fun k => (a.2 k).elim⟩)

theorem nonzero_matching (m : Match s t u v) (h : 0<nu s t) :
    allChildren s t=allChildren u v := some_bare m (positive_matching_bare h)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem some_bare_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, leaves p.s=0 ∨ leaves p.t=0) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,b⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact some_bare (observations hg hh hd e p q) b

end D7.Trunk
