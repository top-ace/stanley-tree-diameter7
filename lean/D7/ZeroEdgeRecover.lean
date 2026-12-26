import D7.ZeroEdgeLabels

/-!
# Recovery of all terminal edges

The first derivative at g = 0 gives the entire edge table after the
centre-to-child edges are accounted for. For zero centres its part
with positive parent labels is exactly the aggregate required by the
positive-branch argument. Direct terminals contribute no such edge.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

theorem table_cost_injective {a b : TypedTable} (ha : ValidTable a) (hb : ValidTable b)
    (he : tableCost formalY labelZ a = tableCost formalY labelZ b) : a=b := by
  let _ := label_char_zero
  let S := ((a+b).map Prod.fst).toFinset
  have mem (k : Kind) : k ∈ S ↔ ∃ i ∈ a+b, i.1=k :=
    Multiset.mem_toFinset.trans Multiset.mem_map
  have hp (k : Kind) (hk : k ∈ S) : 0 < k.1 := by
    obtain ⟨i,hi,rfl⟩ := (mem _).mp hk
    exact ((Multiset.mem_add.mp hi).elim (ha i) (hb i)).1
  have ma (i : Kind × ℕ) (hi : i ∈ a) : i.1 ∈ S :=
    (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inl hi),rfl⟩
  have mb (i : Kind × ℕ) (hi : i ∈ b) : i.1 ∈ S :=
    (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inr hi),rfl⟩
  change tableCost (varY LabelField) (constY formalZ) a =
    tableCost (varY LabelField) (constY formalZ) b at he
  rw [typed_group formalZ a S ma,typed_group formalZ b S mb] at he
  let c := fun k : Kind => tipShares formalZ (tipRow a k) - tipShares formalZ (tipRow b k)
  have e : ∀ k ∈ S, c k = 0 := by
    apply type_shares_independent formalZ c (varY_ne _) hp (.inl (independent_powers _))
    simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib,he,sub_self]
  apply Multiset.ext.mpr
  rintro ⟨k,i⟩
  by_cases hk : k ∈ S
  · have ht := tipShares_inj (tip_row_positive ha k) (tip_row_positive hb k)
      (sub_eq_zero.mp (e k hk))
    rw [←Deck.count_fibre,←Deck.count_fibre]
    exact congrArg (Multiset.count i) ht
  rw [Multiset.count_eq_zero.mpr (fun h => hk (ma (k,i) h)),
    Multiset.count_eq_zero.mpr (fun h => hk (mb (k,i) h))]

variable {s t u v : Trunk.Side}

theorem typed_edges (m : Trunk.Match s t u v) (e : EdgePlacement s t u v) :
    typedTable s + typedTable t = typedTable u + typedTable v :=
  table_cost_injective (valid_joint_table m.left m.right) (valid_joint_table m.left' m.right')
    (table_cost_eq formalY labelZ m e (edge_regular_form formalZ (independent_powers _))
      (varY_ne _) (variable_constant_ne _))

def keepPositive (A : TypedTable) := A.filter fun a => a.1.2 ≠ 0

lemma keep_add (A B : TypedTable) :
    keepPositive (A+B) = keepPositive A + keepPositive B := Multiset.filter_add ..

lemma keep_branches (s : Trunk.Side) :
    keepPositive (Deck.edges (childData s)) = Deck.edges (Deck.bright s) := by
  induction s using Multiset.induction_on with
  | empty => simp [keepPositive,childData,children,Deck.edges,Deck.bright]
  | cons b s ih =>
    by_cases hr : row b=0 <;> by_cases hl : label b=0 <;>
      simp [keepPositive,childData,children,Deck.edges,Deck.bright,hr,hl,
        Multiset.filter_map,childType,tag] at ih ⊢ <;> exact ih

lemma keep_side (hs : leaves s = 0) :
    keepPositive (typedTable s) = Deck.edges (Deck.bright s) := by
  rw [typedTable,keep_add,keep_branches]
  have e : keepPositive ((direct s).map (Prod.mk (centreType s))) = 0 := by
    simp [keepPositive,Multiset.filter_map,centreType,hs]
  rw [e,zero_add]

theorem positive_edges (m : Trunk.Match s t u v) (e : EdgePlacement s t u v)
    (a : BarePair s t) (b : BarePair u v) :
    Deck.edges (Deck.bright s + Deck.bright t) = Deck.edges (Deck.bright u + Deck.bright v) := by
  have k := congrArg keepPositive (typed_edges m e)
  rw [keep_add,keep_add,keep_side a.1,keep_side a.2,keep_side b.1,keep_side b.2] at k
  rw [Deck.edges_add,Deck.edges_add,k]

end D7.Zero
