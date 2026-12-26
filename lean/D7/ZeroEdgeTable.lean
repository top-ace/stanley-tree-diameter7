import D7.ZeroEdgeJoin
import D7.PositiveTypes

/-!
# Removing centre-to-child edges from the typed derivative

A terminal edge is recorded by the type of its parent and the label
of the terminal. Only the two centre types and the assignment of child
types to distinct centres are needed here. The zero-child rows may
still be unknown. The argument also applies if a centre has no such row.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

abbrev TypedTable := Multiset (Kind × ℕ)

def typedTable (s : Trunk.Side) : TypedTable :=
  (direct s).map (Prod.mk (centreType s)) + Deck.edges (childData s)

def childKinds (s : Trunk.Side) := (childData s).map childType

structure EdgePlacement (s t u v : Trunk.Side) : Prop where
  left : centreType s = centreType u
  right : centreType t = centreType v
  layout : centreType s = centreType t ∨
    (childKinds s = childKinds u ∧ childKinds t = childKinds v)

variable {K : Type} [Field K] (y z : K)

def tableCost (l : TypedTable) :=
  (l.map fun a => typeShare y z a.1 * response (z^a.2)).sum

lemma table_add (l k : TypedTable) :
    tableCost y z (l+k) = tableCost y z l + tableCost y z k := by simp [tableCost]

lemma table_part (t : Kind) (c : Row) :
    tableCost y z (c.map (Prod.mk t)) = typeShare y z t * tipShares z c := by
  rw [tableCost,Multiset.map_map,tipShares,←Multiset.sum_map_mul_left]
  rfl

lemma table_branches (s : Trunk.Side) :
    tableCost y z (Deck.edges (s.map tag)) = (s.map (limbEdge y z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Deck.edges,tableCost]
  | cons b s ih =>
    rw [Multiset.map_cons,←Multiset.singleton_add,Deck.edges_add,table_add,ih,
      Multiset.map_cons,Multiset.sum_cons,show Deck.edges {tag b} =
        (row b).map (Prod.mk (childType (tag b))) by simp [Deck.edges,tag],table_part]
    rfl

lemma inside_table (s : Trunk.Side) :
    insideEdges y z s = tableCost y z (Deck.edges (childData s)) := by
  rw [insideEdges,←split_active s,Multiset.map_add,Multiset.sum_add,childData,table_branches]
  have e : (((active s).filter fun b => row b = 0).map (limbEdge y z)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro w hw
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hw
    simp [limbEdge,tipShares,(Multiset.mem_filter.mp hb).2]
  rw [e,zero_add]

lemma roots_arms (s : Trunk.Side) :
    incidentRoots y z s = tipShares z (direct s) + shares y z (childKinds s) := by
  have e := congrArg (shares y z) (split_types s)
  rw [share_add] at e
  unfold incidentRoots childShare
  simpa only [childKinds,shares,Multiset.map_map,Function.comp_def,
    tipShares,typeShare,edgeWeight,tipType,pow_zero,one_mul] using e

lemma side_table (s : Trunk.Side) :
    sideEdges y z s =
      tableCost y z (typedTable s) + typeShare y z (centreType s) * shares y z (childKinds s) := by
  rw [sideEdges,inside_table,roots_arms,typedTable,table_add,table_part]
  ring

variable {s t u v : Trunk.Side}

lemma placed_arms (m : Trunk.Match s t u v) (e : EdgePlacement s t u v) :
    typeShare y z (centreType s) * shares y z (childKinds s) +
      typeShare y z (centreType t) * shares y z (childKinds t) =
      typeShare y z (centreType u) * shares y z (childKinds u) +
      typeShare y z (centreType v) * shares y z (childKinds v) := by
  rw [←e.left,←e.right]
  rcases e.layout with he|⟨a,b⟩
  · have h := m.child_types (by rw [centres,centres,e.left,e.right])
    rw [allChildren,allChildren,Multiset.map_add,Multiset.map_add] at h
    rw [he,←mul_add,←mul_add,←share_add,←share_add,childKinds,childKinds,childKinds,childKinds,h]
  rw [a,b]

theorem table_cost_eq (m : Trunk.Match s t u v) (e : EdgePlacement s t u v)
    (h : regularEdge y z) (hy : y ≠ 0) (hd : y ≠ z) :
    tableCost y z (typedTable s + typedTable t) = tableCost y z (typedTable u + typedTable v) := by
  have k := all_edges_eq y z m h hy hd
  rw [allEdges,allEdges,side_table,side_table,side_table,side_table,←e.left,←e.right] at k
  have r := placed_arms y z m e
  rw [←e.left,←e.right] at r
  rw [table_add,table_add]
  linear_combination k-r

def ValidTable (T : TypedTable) := ∀ a ∈ T, 0 < a.1.1 ∧ 0 < a.2

lemma valid_table (hs : Alive s) : ValidTable (typedTable s) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with ha|ha
  · obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨centre_positive hs,State.direct_pos _ hi⟩
  obtain ⟨j,hj,h⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2,row_pos b i hi⟩

lemma valid_joint_table (hs : Alive s) (ht : Alive t) : ValidTable (typedTable s+typedTable t) := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (valid_table hs a) (valid_table ht a)

end D7.Zero
