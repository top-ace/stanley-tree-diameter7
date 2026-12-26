import D7.RowRecEdgeCard

/-!
# The remaining three-edge possibility is impossible

On three labels, two disjoint neighbor pairs with the same reciprocal
sum must consist of a double label and the other two labels. The doubled
label is uniquely determined by the average of all three reciprocals.
Using the same doubled label at every vertex violates edge symmetry.
-/

noncomputable section
namespace D7.RowRec

def doubled (S : Finset ℕ) (R : Row) : Prop :=
  ∃ m∈S, 3*reciprocal m=∑ j ∈ S, reciprocal j ∧
    ∀ j∈S, R.count j=if j=m then 2 else 1

lemma doubled_left {S : Finset ℕ} {a b c d : ℕ} (hS : S.card=3)
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (ne : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (same : reciprocal a+reciprocal b=reciprocal c+reciprocal d) :
    doubled S (({a,b}:Row)+{c,d}) := by
  have sub : ({a,b,c} : Finset ℕ) ⊆ S := by
    intro j hj
    rcases (show j=a ∨ j=b ∨ j=c by simpa using hj) with rfl|rfl|rfl <;> assumption
  have all := Finset.eq_of_subset_of_card_le sub (by simp [hS,ne,ac,bc])
  have eq : d=c := by
    rw [←all] at hd
    simpa [ad.symm,bd.symm] using hd
  subst d
  refine ⟨c,hc,?_,?_⟩
  · rw [←all,Finset.sum_insert (by simp [ne,ac] : a ∉ ({b,c}:Finset ℕ)),Finset.sum_pair bc]
    linarith
  · intro j hj
    rw [←all] at hj
    rcases (show j=a ∨ j=b ∨ j=c by simpa using hj) with rfl|rfl|rfl <;>
      simp [ne,ac,bc,ne.symm,ac.symm,bc.symm]

lemma disjoint_doubled {S : Finset ℕ} {X Y : Row} (hS : S.card=3)
    (xs : ∀ j∈X, j∈S) (ys : ∀ j∈Y, j∈S) (xc : X.card=2) (yc : Y.card=2)
    (sep : ∀ j∈X, j∉Y) (same : form reciprocal X=form reciprocal Y) :
    doubled S (X+Y) := by
  obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp xc
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp yc
  have ha := xs a (by simp)
  have hb := xs b (by simp)
  have hc := ys c (by simp)
  have hd := ys d (by simp)
  have ac : a≠c := fun h => sep a (by simp) (by simp [h])
  have ad : a≠d := fun h => sep a (by simp) (by simp [h])
  have bc : b≠c := fun h => sep b (by simp) (by simp [h])
  have bd : b≠d := fun h => sep b (by simp) (by simp [h])
  have he : reciprocal a+reciprocal b=reciprocal c+reciprocal d := by
    simpa [form] using same
  by_cases hab : a=b
  · have hcd : c≠d := by
      intro hcd
      rw [hab,hcd] at he
      exact bd (reciprocal_injective (by linarith))
    rw [add_comm]
    exact doubled_left hS hc hd ha hb hcd ac.symm bc.symm ad.symm bd.symm he.symm
  · exact doubled_left hS ha hb hc hd hab ac ad bc bd he

variable {W U : Side}

theorem EdgeResidual.impossible (e : EdgeResidual W U) : False := by
  let S := W.sum.toFinset
  have hS : S.card=3 := e.support_card
  have each (i : ℕ) (hi : i∈S) : doubled S (neighbors W i+neighbors U i) :=
    disjoint_doubled hS
      (fun j hj => Multiset.mem_toFinset.mpr (neighbor_label e.sw hj))
      (fun j hj => Multiset.mem_toFinset.mpr (e.right_label hj))
      (e.degree_two (Multiset.mem_toFinset.mp hi))
      ((e.degrees i).symm.trans (e.degree_two (Multiset.mem_toFinset.mp hi)))
      (fun _ hi => e.separate hi) (e.same i)
  obtain ⟨a,ha⟩ := e.some
  obtain ⟨m,hm,avg,_⟩ := each a ha
  have counts (i j : ℕ) (hi : i∈S) (hj : j∈S) :
      (neighbors (W+U) i).count j=if j=m then 2 else 1 := by
    obtain ⟨x,_,val,h⟩ := each i hi
    have eq : x=m := reciprocal_injective (by linarith)
    rw [neighbors_add,←eq,h j hj]
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(S.erase m).card by
    rw [Finset.card_erase_of_mem hm,hS]; decide)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hb
  have he := neighbor_symmetry (W+U) b m
  rw [counts b m mem hm,counts m b hm mem,ite_eq_left rfl,ite_eq_right ne] at he
  omega

lemma zero_polar (sw : rowsOf 2 W) (v : Vector) :
    mixed W (reciprocalPower 0) v 1 1=2*form v W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,form]
  | cons c W ih =>
    have h : form (reciprocalPower 0) c=2 := by
      rw [show reciprocalPower 0=(fun _ => 1) by funext i; simp [reciprocalPower],
        form_const,sw c (by simp)]; norm_num
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,ih sw.tail,h,pow_one,pow_one,
      Multiset.sum_cons,show form v (c+W.sum)=form v c+form v W.sum by simp [form]]
    ring

theorem weak_three_pairs (sw : rowsOf 2 W) (su : rowsOf 2 U)
    (card : W.card=3) (agg : W.sum=U.sum) (ne : W≠U) : halfDetected W U 2 := by
  refine ⟨1,by decide,rfl,?_,?_⟩
  · intro i hi v
    rw [show i=0 by omega,bilinearChange,zero_polar sw,zero_polar su,agg,sub_self]
  by_contra! bad
  have hform (i : ℕ) : form reciprocal (neighbors W i)=form reciprocal (neighbors U i) := by
    have h := bad (coordinate i)
    rw [bilinearChange,show reciprocalPower 1=reciprocal by funext j; simp [reciprocalPower],
      neighbor_form,neighbor_form,agg,sub_eq_zero,add_right_cancel_iff] at h
    exact h
  have hc : W.card=U.card := by
    have h := congrArg Multiset.card agg
    rw [edge_volume sw,edge_volume su] at h
    omega
  apply EdgeResidual.impossible (W:=W-U) (U:=U-W)
  refine ⟨fun c h => sw c (Multiset.mem_of_le (Multiset.sub_le_self _ _) h),
    fun c h => su c (Multiset.mem_of_le (Multiset.sub_le_self _ _) h),
    side_residual hc ne,(Multiset.card_le_card (Multiset.sub_le_self _ _)).trans card.le,?_,
    fun _ h => no_common h,?_⟩
  · apply add_right_cancel (b:=(W∩U).sum)
    rw [←Multiset.sum_add,←Multiset.sum_add,Multiset.sub_add_inter,Multiset.inter_comm,
      Multiset.sub_add_inter,agg]
  · intro i
    have he (A B : Side) :
        form reciprocal (neighbors (A+B) i)=form reciprocal (neighbors A i)+form reciprocal (neighbors B i) := by
      simp [neighbors_add,form]
    apply add_right_cancel (b:=form reciprocal (neighbors (W∩U) i))
    rw [←he,←he,Multiset.sub_add_inter,Multiset.inter_comm,Multiset.sub_add_inter,hform i]

end D7.RowRec
