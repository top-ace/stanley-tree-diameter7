import D7.PowerColumns

/-!
# Orienting the terminal edges

At the largest unresolved size p the symmetric incidence matrix rules
out differences at labels above p. The known padded zero count leaves
at most p positive labels. Evaluation against p reciprocal powers is
then injective, including the constant power.
-/
noncomputable section
namespace D7.Inc
open RowRec

lemma sum_power (c : Row) (k : ℕ) (T : Finset ℕ) (h : c.toFinset ⊆ T) :
    power c k = ∑ i ∈ T, node i ^ k * (c.count i:ℚ) := by
  simp only [power,moment,Multiset.map_map,Function.comp_def,Finset.sum_multiset_map_count,
    nsmul_eq_mul,mul_comm (↑(_ : ℕ):ℚ)]
  apply Finset.sum_subset h
  intro i _ hi
  simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)]

lemma distinguish {a b : Row} {p : ℕ}
    (mom : ∀ k, k<p → power a k=power b k)
    (outside : ∀ i, i=0 ∨ p < i → a.count i=b.count i) : a=b := by
  let T := a.toFinset ∪ b.toFinset
  let d := fun i : ℕ => (a.count i:ℚ) - b.count i
  let S := T.filter fun i => d i ≠ 0
  have hs : S.card≤p := by
    have h : S ⊆ Finset.Icc 1 p := by
      intro i hi
      have hz := (Finset.mem_filter.mp hi).2
      have e : ¬(i=0 ∨ p < i) := fun h => hz (by simp [d,outside i h])
      exact Finset.mem_Icc.mpr (by omega)
    simpa using Finset.card_le_card h
  have he (k : ℕ) (hk : k<p) : ∑ i ∈ S, node i ^ k * d i=0 := by
    have q : S ⊆ T := Finset.filter_subset _ _
    rw [Finset.sum_subset q]
    · simp only [d,mul_sub,Finset.sum_sub_distrib]
      rw [←sum_power a k _ Finset.subset_union_left,
          ←sum_power b k _ Finset.subset_union_right,mom k hk,sub_self]
    intro i hi h
    have hd : d i=0 := by
      by_contra ne
      exact h (Finset.mem_filter.mpr ⟨hi,ne⟩)
    rw [hd,mul_zero]
  let e := S.equivFin.symm
  let z : Fin S.card → ℚ := fun i => node (e i).val
  let w : Fin S.card → ℚ := fun i => d (e i).val
  have inj : Function.Injective z := by
    have hn : Function.Injective node :=
      neg_injective.comp (inv_injective.comp Nat.cast_injective)
    exact hn.comp (Subtype.val_injective.comp e.injective)
  have h0 : w=0 := by
    apply Rank.vandermonde_zero z w inj
    intro i
    rw [←he i.val (i.isLt.trans_le hs),←Finset.sum_attach S]
    exact e.sum_comp (fun k : S => node k.val ^ i.val * d k.val)
  apply Multiset.ext'
  intro i
  by_contra ne
  have hm : i ∈ T := by
    by_contra h
    simp [T] at h
    exact ne ((Multiset.count_eq_zero.mpr h.1).trans (Multiset.count_eq_zero.mpr h.2).symm)
  have hi : i ∈ S := Finset.mem_filter.mpr ⟨hm,by simp [d,sub_ne_zero,ne]⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have x := congrFun h0 j
  apply (Finset.mem_filter.mp hi).2
  simpa [w,hj] using x

def freq (A : Side) (p i : ℕ) := (group A p).sum.count i

theorem orient {A B : Side} (e : A.map N=B.map N)
    (hz : ∀ p, freq A p 0=freq B p 0)
    (sym : ∀ p i, 0<p → 0 < i →
      freq A p i + freq A i p = freq B p i + freq B i p) :
    ∀ p, (group A p).sum=(group B p).sum := by
  classical
  let bad := fun i => (group A i).sum≠(group B i).sum
  let S := (profile A).toFinset.filter bad
  have mem {p} (h : bad p) : p ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    by_contra hn
    have zero : (group A p).card=0 := by
      rw [group_card]
      exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hn)
    have z' := (group_card_eq e p).symm.trans zero
    exact h (by rw [Multiset.card_eq_zero.mp zero,Multiset.card_eq_zero.mp z'])
  intro q
  by_contra ne
  obtain ⟨p,hp,top⟩ := S.exists_max_image id ⟨q,mem ne⟩
  apply (Finset.mem_filter.mp hp).2
  have empty (U : Side) : (group U 0).sum=0 := by
    apply Multiset.sum_eq_zero
    intro a ha
    exact Multiset.card_eq_zero.mp (Multiset.mem_filter.mp ha).2.symm
  by_cases k : p=0
  · rw [k,empty,empty]
  apply distinguish (p:=p) (power_union e p)
  intro i hi
  rcases hi with rfl|hi
  · exact hz _
  have hm : (group A i).sum=(group B i).sum := by
    by_contra h
    exact hi.not_ge (top i (mem h))
  have s := sym p i (Nat.pos_of_ne_zero k) (by omega)
  unfold freq at s
  rw [hm] at s
  exact add_right_cancel s

end D7.Inc
