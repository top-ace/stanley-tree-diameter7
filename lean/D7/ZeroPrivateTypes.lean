import D7.ZeroPrivatePole

/-!
# Positive roots and the two typed sides

The excess records the difference between the actual positive child
types and the same roots treated as terminals. The latter have first
coordinate zero and are removed after the two-variable comparison.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def rootAsTips (s : Trunk.Side) := (positive s).map (fun j => tipType j.1)

lemma excess_pair (s : Trunk.Side) (y z : ℚ) :
    excessTypes y z s = typeValue y z (litKinds s) - typeValue y z (rootAsTips s) := by
  rw [excessTypes,typeValue,typeValue,litKinds,rootAsTips,Multiset.map_map,Multiset.map_map,
    ←Multiset.sum_map_sub]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i _
  simp [childType,tipType]
  ring

lemma remove_tip_roots (s t : Trunk.Side) :
    ((litKinds s + rootAsTips t).filter fun p => p.1≠0) = litKinds s := by
  rw [Multiset.filter_add]
  have h : ((rootAsTips t).filter fun p => p.1≠0) = 0 := by
    simp [rootAsTips,Multiset.filter_map,tipType]
  rw [h,add_zero]
  apply Multiset.filter_eq_self.mpr
  intro p hp
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact (State.positive_size hj).ne'

variable {s t u v : Trunk.Side}

theorem Quiet.near_lit (e : Quiet s t u v) (ht : zeroRows t≠0) : litKinds s=litKinds u := by
  have he : litKinds s + rootAsTips u=litKinds u + rootAsTips s := by
    apply kind_grid_inj
    intro y z hz hy
    obtain ⟨g,hg,h⟩ := incidence_parameter hz hy
    have q := e.excess_eq ht (zero_lt_one.trans (hz.trans hy)) hg h
    rw [←e.first_degree ht] at q
    have k := mul_left_cancel₀ (sub_ne_zero.mpr (rate_ne_one (hz.trans hy) hg _)) q
    rw [excess_pair,excess_pair] at k
    simp only [typeValue,Multiset.map_add,Multiset.sum_add] at k ⊢
    linear_combination k
  rw [←remove_tip_roots s u,he,remove_tip_roots]

lemma Quiet.near_kinds (e : Quiet s t u v) (ht : zeroRows t≠0) : childKinds s = childKinds u := by
  simpa only [child_kinds_split,Trunk.widths,e.empty,e.empty',Multiset.map_zero,zero_add,litKinds]
    using e.near_lit ht

lemma Quiet.far_kinds (e : Quiet s t u v) (ht : zeroRows t≠0) : childKinds t = childKinds v := by
  have he := e.trees.interior
  have hc : centreType s=centreType u := Prod.ext (e.first_degree ht) (e.bare.trans e.bare'.symm)
  rw [inner,inner,centres,centres,hc,e.head ht,allChildren,allChildren,Multiset.map_add,
    Multiset.map_add,←childKinds,←childKinds,←childKinds,←childKinds,e.near_kinds ht] at he
  exact add_left_cancel (add_left_cancel he)

lemma Quiet.root_labels (e : Quiet s t u v) (ht : zeroRows t≠0) :
    (positive s).map Prod.fst = (positive u).map Prod.fst := by
  have h := congrArg (Multiset.map Prod.snd) (e.near_lit ht)
  simpa only [litKinds,Multiset.map_map,Function.comp_def,childType] using h

lemma Quiet.row_iff (e : Quiet s t u v) (ht : zeroRows t≠0) :
    zeroRows t=zeroRows v ↔ direct s=direct u := by
  have h := (e.read ht).2
  rw [jointRows,jointRows,private_split e.left,private_split e.symm.left,e.root_labels ht] at h
  constructor
  · intro eq
    rw [eq,←Multiset.singleton_add,←Multiset.singleton_add] at h
    exact add_right_cancel (Multiset.singleton_inj.mp (add_right_cancel h))
  intro eq
  rw [eq] at h
  exact (Multiset.cons_inj_right _).mp h

lemma Quiet.prepared_of_rows (e : Quiet s t u v) (ht : zeroRows t≠0) (h : zeroRows t=zeroRows v) :
    Single.Prepared s t u v :=
  ⟨e.empty.trans e.empty'.symm,h,(e.row_iff ht).mp h,
    by rw [e.head ht,e.near_kinds ht],e.far_kinds ht,fun _ => e.head ht⟩

theorem Quiet.prepared_regular (e : Quiet s t u v) (ht : zeroRows t≠0)
    (h : State.effective t≠0) : Single.Prepared s t u v := by
  have hv : State.effective v≠0 := by
    have k := e.positive_degree ht
    rw [effective_degree,effective_degree,e.counts] at k
    rwa [←add_right_cancel k]
  exact e.prepared_of_rows ht (e.regular_rows h hv)

end D7.Zero
