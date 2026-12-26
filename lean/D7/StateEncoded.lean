import D7.StateSingle

/-!
# Encoding core types in a single exponent

With no zero vertices, substitute z=t and y=t^m. A type (d,h)
then has exponent md+h. After a transverse variation of v, the
normalized linear coefficient is the sum over edges of products
of the endpoint chances, just as on the original tree.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def encodeType (m : ℕ) (p : Kind) := m*p.1+p.2

def encodedBranch (m : ℕ) (i : ℕ) (j : Tag) : EdgeList :=
  ends i (encodeType m (childType j)) ::ₘ j.2.map (ends (encodeType m (childType j)))

def encodedSide (m : ℕ) (s : Side) : EdgeList :=
  let i := encodeType m (centreType s)
  (direct s).map (ends i) + ((positive s).map (encodedBranch m i)).sum

def encodedEdges (m : ℕ) (s t : Side) :=
  ends (encodeType m (centreType s)) (encodeType m (centreType t)) ::ₘ
    (encodedSide m s + encodedSide m t)

def freeSide (s : Side) : Prop := Trunk.leaves s ≠ 0 ∧ zeroRows s=0

lemma encode_power (z : ℚ) (m : ℕ) (p : Kind) :
    (z^m)^p.1 * z^p.2 = z^encodeType m p := by
  rw [encodeType,pow_add,pow_mul]

lemma free_degree {s : Side} (h : freeSide s) : effective s = Trunk.degree s := by
  have hw : widths s=0 := by simp [widths,h.2]
  rw [effective,direct_total,hw,Multiset.card_zero]
  omega

lemma encoded_ordered (m : ℕ) (s t : Side) : ordered (encodedEdges m s t) := by
  have h (c : Row) (i : ℕ) : ordered (c.map (ends i)) := by
    intro p hp
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hp
    exact ends_le _ _
  have e (a : Side) : ordered (encodedSide m a) := by
    intro p hp
    simp only [encodedSide,Multiset.mem_add,in_sum_map] at hp
    rcases hp with hp|⟨j,_,hp⟩
    · exact h _ _ _ hp
    rw [encodedBranch,Multiset.mem_cons] at hp
    rcases hp with rfl|hp
    · exact ends_le _ _
    exact h _ _ _ hp
  intro p hp
  rw [encodedEdges,Multiset.mem_cons,Multiset.mem_add] at hp
  rcases hp with rfl|hp|hp
  · exact ends_le _ _
  · exact e _ _ hp
  exact e _ _ hp

variable (x z : ℚ) (m : ℕ)

def chanceSum (c : Row) := (c.map (chance x z)).sum
def branchChance (j : Tag) := chance x z (encodeType m (childType j))
def insideScore (j : Tag) := branchChance x z m j * chanceSum x z j.2
def firstCost (s : Side) := ((positive s).map (insideScore x z m)).sum
def secondCost (s : Side) := chanceSum x z (direct s) +
  ((positive s).map (branchChance x z m)).sum

lemma attached_cost (c : Row) (i : ℕ) :
    edgeSum x z (c.map (ends i)) = chance x z i * chanceSum x z c := by
  simp only [edgeSum,Multiset.map_map,Function.comp_def,ends_score,
    Multiset.sum_map_mul_left,chanceSum]

lemma encoded_cost (s : Side) :
    edgeSum x z (encodedSide m s) = firstCost x z m s +
      chance x z (encodeType m (centreType s)) * secondCost x z m s := by
  rw [encodedSide,edgeSum_add,attached_cost,firstCost,secondCost]
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp [edgeSum]
  | cons j l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,edgeSum_add,encodedBranch,
      edgeSum_cons,attached_cost,insideScore,branchChance]
    linear_combination ih

end D7.State

