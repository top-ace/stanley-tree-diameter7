import D7.RowRecPrefix

/-!
# Removing known groups before counting a change

A short group is reconstructed directly from its moments. At a size
active on only one remaining side, the monic multiset there follows by
cancelling the other group in the auxiliary data.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {F G : Directions} {p h : ℕ}

lemma Family.moving_left (e : Family L M h F G) : (moving L F).Nonempty := by
  obtain ⟨z,p,hp⟩ := e.nonzero
  by_contra empty
  have zero : F z=0 := by
    funext q
    by_contra hn
    have hm : h≤L.count q := le_of_not_gt fun lt => hn ((e.valid z).left q lt)
    exact empty ⟨q,moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hm),z,hn⟩⟩
  have hz : (column L h (F z)).divX=0 := by simp [zero,column]
  have hg := (Relation.left_zero e.sizes (e.valid z) hz).2
  exact hp.elim (fun ne => ne (congrFun zero p)) (fun ne => ne (congrFun hg p))

lemma Family.moving_cases (e : Family L M h F G) (hp : p ∈ moving (L+M) (F+G)) :
    p∈moving L F ∨ p∈moving M G := by
  obtain ⟨_,z,hz⟩ := moving_mem.mp hp
  by_cases hf : F z p=0
  · have hn : G z p≠0 := fun h => hz (by simp [hf,h])
    have le : h≤M.count p := le_of_not_gt (fun lt => hn ((e.valid z).right p lt))
    exact Or.inr (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le le),z,hn⟩)
  · have le : h≤L.count p := le_of_not_gt (fun lt => hf ((e.valid z).left p lt))
    exact Or.inl (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le le),z,hf⟩)

variable {A B U V : Side}

lemma short_group (same : profile A=profile U) (low : ∀ z, earlier z A U h)
    (lt : (profile A).count p<h) : group A p=group U p :=
  (group_below low p).recover (group_same same p) (by rwa [group_card])

lemma Weak.flip (data : Weak (A+B) (U+V)) : Weak (B+A) (V+U) := by
  rw [add_comm B A,add_comm V U]
  exact data

lemma Weak.residual (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (hp : 3≤p) : (group A p).map N=(group U p).map N := by
  have he := data.high p hp
  rw [group_add,group_add,Multiset.map_add,Multiset.map_add,off] at he
  exact add_right_cancel he

lemma Weak.residual_two (data : Weak (A+B) (U+V)) (off : group B 2=group V 2) :
    rowMoment (group A 2) reciprocal 2=rowMoment (group U 2) reciprocal 2 := by
  have he := data.two
  rw [group_add,group_add,rowMoment_add,rowMoment_add,off] at he
  exact add_right_cancel he

lemma activated (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (low : ∀ z, earlier z A U h)
    (onSize : p∈moving (profile A) (differences A U h)) : 2≤p ∧ (3≤h → 3≤p) := by
  have hp := pos p (moving_mem.mp onSize).1
  have ne : group A p≠group U p := fun he => group_off he onSize
  have lower : 2≤p := by
    by_contra! lt
    have e : p=1 := by omega
    subst p
    exact ne ((group_below low 1).singles hh (group_rows A 1) (group_rows U 1))
  refine ⟨lower,?_⟩
  intro high
  by_contra! lt
  have e : p=2 := by omega
  subst p
  exact ne ((group_below low 2).pairs high (group_rows A 2) (group_rows U 2))

lemma isolated (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (same : profile A=profile U)
    (low : ∀ z, earlier z A U h) (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (onSize : p∈moving (profile A) (differences A U h)) :
    h<(profile A).count p ∧ 2*h-2≤(profile A).count p := by
  have hp := pos p (moving_mem.mp onSize).1
  have high := (activated hh pos low onSize).2
  have ne : group A p≠group U p := fun he => group_off he onSize
  have large (he : 3≤p) : h<(profile A).count p ∧ 2*h-2≤(profile A).count p := by
    by_contra bad
    apply ne
    apply few_rows hh hp (group_rows A p) (data.residual off he) (group_below low p)
    rw [group_card]
    omega
  by_cases hs : 3≤p
  · exact large hs
  have ht : p=2 := by have := (activated hh pos low onSize).1; omega
  subst p
  have h₂ : h=2 := by omega
  have e : h<(profile A).count 2 := by
    apply group_strict same low hp hh onSize
    intro z hz
    rw [entry_expr,weak_restriction hh hp (group_rows A 2) (group_rows U 2) (group_same same 2)
      (group_below low 2) (data.residual off) (fun _ => data.residual_two off) z hz,sub_self,mul_zero]
  exact ⟨e,by omega⟩

end D7.RowRec
