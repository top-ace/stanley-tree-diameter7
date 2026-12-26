import D7.ZeroPairExchange

/-!
# The direct terminal lists on an unequal isolated edge are fixed

After adding the signed correction to opposite sides the tables are
equal. At the smaller centre type, all true contributions are the
known direct terminals. The correction then forces equality of the
two allegedly distinct labels. This includes the endpoint degrees
one and two.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma tip_row_add (a b : TypedTable) (k : Kind) :
    tipRow (a+b) k = tipRow a k + tipRow b k := by simp [tipRow]

lemma tip_row_extra_pos {d h : ℕ} (hd : 0 < d) (hh : 0 < h) :
    tipRow (extraPositive d h) (d,0) = 0 := by
  simp [tipRow,extraPositive,hd.ne',hh.ne']

lemma tip_row_extra_neg {d h : ℕ} (hd : 0 < d) (hh : 0 < h) :
    tipRow (extraNegative d h) (d,0) = {h+h} := by
  simp [tipRow,extraNegative,hd.ne',hh.ne',Multiset.filter_singleton]

lemma no_bright_zero (s : Trunk.Side) (d : ℕ) :
    tipRow (Deck.edges (positive s)) (d,0) = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro i hi
  obtain ⟨a,ha,_⟩ := Multiset.mem_map.mp hi
  obtain ⟨ha,he⟩ := Multiset.mem_filter.mp ha
  obtain ⟨j,hj,ha⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨l,_,rfl⟩ := Multiset.mem_map.mp ha
  exact (Multiset.mem_filter.mp hb).2 (congrArg Prod.snd he)

variable {s t u v : Trunk.Side} {j k : Tag}

lemma zero_type_row (hs : leaves s=0) (hw : widths s=0) (d : ℕ) :
    tipRow (typedTable s) (d,0) = if degree s=d then direct s else 0 := by
  have he : childData s=positive s := by rw [←split_children,State.width_empty hw,
    Multiset.map_zero,zero_add]
  rw [typedTable,tip_row_add,he,no_bright_zero,add_zero]
  have hc : centreType s=(degree s,0) := Prod.ext rfl hs
  rw [hc]
  by_cases e : degree s=d <;> simp [tipRow,Multiset.filter_map,e,Multiset.map_map]

lemma Exchange.tables (m : Exchange s t u v j k) :
    typedTable s + typedTable t + extraPositive (degree s) j.1 + extraNegative (degree s) k.1 =
    typedTable u + typedTable v + extraPositive (degree s) k.1 + extraNegative (degree s) j.1 := by
  have reg : regularEdge formalY labelZ := edge_regular_form formalZ (independent_powers _)
  have hd : 0 < degree s := centre_positive m.compare.left
  have hj := positive_label m.first
  have hk := positive_label m.second
  obtain ⟨a,b⟩ := extra_valid hd hj
  obtain ⟨c,d⟩ := extra_valid hd hk
  apply table_cost_injective (((valid_joint_table m.compare.left m.compare.right).add a).add d)
    (((valid_joint_table m.compare.left' m.compare.right').add c).add b)
  have e := m.score formalY labelZ reg (varY_ne _) (variable_constant_ne _)
  rw [extra_scores _ _ reg hd hj,extra_scores _ _ reg hd hk] at e
  simp only [table_add] at e ⊢
  linear_combination e

lemma Exchange.impossible (m : Exchange s t u v j k) : False := by
  have hd : 0 < degree s := centre_positive m.compare.left
  have hj := positive_label m.first
  have hk := positive_label m.second
  have h := congrArg (fun l => tipRow l (degree s,0)) m.tables
  simp only [tip_row_add,tip_row_extra_pos hd hj,tip_row_extra_pos hd hk,tip_row_extra_neg hd hj,
    tip_row_extra_neg hd hk,zero_type_row m.left.1 m.free,zero_type_row m.left.2 m.other,
    zero_type_row m.right.1 m.free',zero_type_row m.right.2 m.other',←m.headA,←m.headB,
    ite_eq_right (Ne.symm m.smaller.ne),ite_true,add_zero,m.direct_first m.smaller] at h
  have k' := Multiset.singleton_inj.mp (add_left_cancel h)
  have e : j.1=k.1 := by omega
  apply m.change_ne
  rw [m.relation.2.2.2,e,sub_self]

theorem EdgePair.direct_both (m : EdgePair s t u v) (d : degree s < degree t) :
    direct s=direct u ∧ direct t=direct v := by
  refine ⟨m.direct_first d,?_⟩
  by_contra h
  obtain ⟨_,_,e⟩ := m.exchange d h
  exact e.impossible

theorem EdgePair.ordered (m : EdgePair s t u v) (d : degree s < degree t) :
    Oriented s t u v := by
  have h : MixedTotals s t u v :=
    ⟨congrArg₂ (·+·) m.no_dark.1 m.no_dark.2,
     congrArg₂ (·+·) (m.direct_both d).1 (m.direct_both d).2⟩
  obtain ⟨a,b⟩ := split_asymmetric m.compare m.toAligned (.inl d.ne)
    h.combined (h.neighbours_eq m.compare m.toAligned)
  exact ⟨m.toAligned,h.1,a,b⟩

end D7.Zero
