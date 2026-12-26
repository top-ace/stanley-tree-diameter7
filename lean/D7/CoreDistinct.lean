import D7.CoreDouble
import D7.RowRecMixed
import D7.ZeroSoloRecover

/-! # The double-star case with different reciprocal sums -/
noncomputable section
open SimpleGraph
namespace D7.Seat
open Trunk Symbol Deck Pole

def distinct (s t : Side) :=
  RowRec.weight (RowRec.profile (zeroRows s))≠RowRec.weight (RowRec.profile (zeroRows t))

variable {s t u v : Side}

theorem different (e : RowRec.MixedData s t u v) (h : distinct s t) :
    bright s=bright u ∧ bright t=bright v := by
  obtain ⟨x,d⟩ := data_exists (zeroRows s)
  obtain ⟨y,f⟩ := data_exists (zeroRows t)
  obtain ⟨r,q⟩ := e.ready
  obtain ⟨a,b⟩ := e.bare
  obtain ⟨hs,ht⟩ := e.nonempty
  apply solve_regular e.trees e.left e.right r q e.total
  intro j h1 h2
  have z := make_relation e.trees e.left e.right r q e.total h1 h2 (e.aggregate h).1
  obtain ⟨k,l⟩ := z.proportional a b hs ht d f
  exact h (same_ratio d f (positive s) (positive t) hs ht k l)

lemma distinct_small (m : Match s t u v) (n : nu s t=2) (h : Zero.countBright s t≤1) :
    allChildren s t=allChildren u v := by
  rcases Nat.lt_or_eq_of_le h with z|z
  · have w : Trunk.positive s+Trunk.positive t=0 := by
      rw [←Multiset.card_eq_zero,Multiset.card_add]
      unfold Zero.countBright at z
      omega
    exact RowRec.pure_match m n w
  exact Zero.solo_children m n z

theorem distinct_children (m : Match s t u v) (n : nu s t=2) (h : distinct s t) :
    allChildren s t=allChildren u v := by
  by_cases k : Zero.countBright s t≤1
  · exact distinct_small m n k
  rcases RowRec.mixed_inputs m n (by omega) with e|e
  · obtain ⟨a,b⟩ := different e h
    exact child_eq e.left e.right (by rw [all,all,a,b])
  obtain ⟨a,b⟩ := different e h
  exact (child_eq e.left e.right (by rw [all,all,a,b])).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {K : SimpleGraph W}

theorem distinct_graph (hg : G.IsTree) (hk : K.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G K)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ distinct p.s p.t) :
    Nonempty (G ≃g K) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hk ((Distance.diameter hg hk e).symm.trans hd)).2
  rw [graph_criterion hg hk hd e,childPool_eq p,childPool_eq q]
  exact distinct_children (observations hg hk hd e p q) n z

end D7.Seat
