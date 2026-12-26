import D7.OneComplete
import D7.StatePositiveRecover

/-!
# Reconstruction of finite trees of diameter seven

The cut table supplies the entire multiset of child branches before
allocation. Splitting on the two original leaf counts of the first
tree suffices. No choice of orientation or prior agreement of the
centres is needed.
-/

open SimpleGraph
namespace D7
open Trunk

/-- Recover the pooled nonterminal children, with all multiplicities. -/
theorem recover_children {s t u v : Side} (m : Match s t u v) :
    allChildren s t = allChildren u v := by
  by_cases a : Trunk.leaves s = 0
  · exact some_bare m (.inl a)
  by_cases b : Trunk.leaves t = 0
  · exact some_bare m (.inr b)
  exact State.positive_recover m ⟨a, b⟩

/-- Recover the full unoriented branch multiset at the central edge. -/
theorem recover_branches {s t u v : Side} (m : Match s t u v) :
    s + t = u + v :=
  m.pool.mpr (recover_children m)

/-- A finite tree of diameter seven is determined among finite trees by
its ordinary chromatic symmetric function. The diameter hypothesis is
needed only on the first tree. -/
theorem diameter_seven {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam = 7) (e : OrdinaryCSFEq G H) :
    Nonempty (G ≃g H) :=
  Trunk.lift hg hh hd e fun _ _ m => recover_children m

end D7
