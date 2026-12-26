import D7.SingleCost

/-! # Degree bounds for the ordinary and marked incidence polynomials -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {r N : ℕ} {s t u v : Trunk.Side}

lemma neighbour_bound {l : Multiset Kind} (le : ∀ k∈l, k.1≤r) :
    (neighbourPoly l).natDegree≤r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e : labelsAt l i=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro j hj
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hj
    obtain ⟨h,rfl⟩ := Multiset.mem_filter.mp ha
    exact hi.not_ge (le _ h)
  rw [coefficient_labels,e]
  simp [labelSum]

lemma neighbour_top {l : Multiset Kind} {k : Kind} (mem : k∈l) (big : ∀ j∈l, j.1≤k.1) :
    (neighbourPoly l).natDegree=k.1 := by
  refine (neighbour_bound big).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coefficient_labels]
  intro h
  have he := label_injective (show labelSum formalZ (labelsAt l k.1)=labelSum formalZ 0 by
    simpa [labelSum] using h)
  have hm : k.2∈labelsAt l k.1 := Multiset.mem_map.mpr ⟨k,Multiset.mem_filter.mpr ⟨mem,rfl⟩,rfl⟩
  simp [he] at hm

lemma far_degree (h : ∀ k∈band t, k.1≤r) :
    (edgePoly (sideTable t)).natDegree≤r := by
  apply neighbour_bound
  intro k hk
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hk
  exact h a.1 (parent_mem ha)

lemma Prepared.far_degree (e : Prepared s t u v) (h : ∀ k∈band t, k.1≤r) :
    (farChange t v).natDegree≤r :=
  natDegree_sub_le _ _ |>.trans (max_le (Single.far_degree h) (Single.far_degree (e.band_eq ▸ h)))

lemma edge_labels (A : TypedTable) (i : ℕ) :
    labelsAt (A.map edgeIndex) i =
      (A.filter fun a => i=a.1.1).map (fun a => a.1.2+a.2) := by
  rw [labelsAt,Multiset.filter_map,Multiset.map_map]
  rfl

theorem Free.near_degree (e : Free s t u v) (h : ∀ k∈band t, k.1≤N)
    (l : degree t≤N) (r : degree v≤N) :
    (nearChange s t u v).natDegree≤N := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have eq := high_counts (inner_valid e.trees.right) (inner_valid e.trees.right')
    (e.low_near h l r)
  have f : (innerTable s t).filter (fun a => i=a.1.1)=
      (innerTable u v).filter (fun a => i=a.1.1) := by
    apply Multiset.ext.mpr
    rintro ⟨k,j⟩
    by_cases h : i=k.1
    · simpa [Multiset.count_filter,h] using eq k j (hi.trans_eq h)
    simp [h]
  rw [nearChange,coeff_sub,edgePoly,edgePoly,coefficient_labels,coefficient_labels,
    edge_labels,edge_labels,f,sub_self]

end D7.Single
