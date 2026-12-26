import D7.RowRecNeighbors

/-!
# Counting the vertices of a residual three-edge comparison

Equality of the reciprocal neighbor sums is impossible on one or two
vertices after cancellation. Each remaining vertex uses two incidences,
so precisely three vertices would have to remain, all of degree two.
-/

noncomputable section
namespace D7.RowRec

lemma form_all (v : Vector) {L : Row} {a : ℕ} (h : ∀ x∈L, x=a) :
    form v L=(L.card:ℚ)*v a := by
  have he : L.map v=L.map (fun _ => v a) :=
    Multiset.map_congr rfl (fun x hx => congrArg v (h x hx))
  rw [form,he,←form,form_const]

variable {W U : Side}

lemma EdgeResidual.some (e : EdgeResidual W U) : W.sum.toFinset.Nonempty := by
  rw [Multiset.toFinset_nonempty,←Multiset.card_pos,edge_volume e.sw]
  exact Nat.mul_pos (by decide) (Multiset.card_pos.mpr e.nonempty)

lemma EdgeResidual.right_label (e : EdgeResidual W U) {i j : ℕ} (h : j∈neighbors U i) :
    j∈W.sum := by
  rw [e.agg]
  exact neighbor_label e.su h

lemma EdgeResidual.many (e : EdgeResidual W U) : 3≤W.sum.toFinset.card := by
  obtain ⟨i,hi⟩ := e.some
  have hd : 0<(neighbors W i).card := by
    rw [neighbor_degree e.sw]
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hi)
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hd)
  obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (hd.trans_eq (e.degrees i)))
  have hxy : x≠y := fun h => e.separate hx (h.symm ▸ hy)
  by_contra! less
  have sub : ({x,y} : Finset ℕ) ⊆ W.sum.toFinset := by
    intro t ht
    rcases (show t=x ∨ t=y by simpa using ht) with rfl|rfl
    · exact Multiset.mem_toFinset.mpr (neighbor_label e.sw hx)
    · exact Multiset.mem_toFinset.mpr (e.right_label hy)
  have all := Finset.eq_of_subset_of_card_le sub (by simp [hxy]; omega)
  have either {t : ℕ} (ht : t∈W.sum) : t=x ∨ t=y := by
    have h := Multiset.mem_toFinset.mpr ht
    rw [←all] at h
    simpa using h
  have left : ∀ t∈neighbors W i, t=x := by
    intro t ht
    exact (either (neighbor_label e.sw ht)).resolve_right (fun h => e.separate ht (h.symm ▸ hy))
  have right : ∀ t∈neighbors U i, t=y := by
    intro t ht
    exact (either (e.right_label ht)).resolve_left (fun h => e.separate hx (h ▸ ht))
  have eq := e.same i
  rw [form_all reciprocal left,form_all reciprocal right,←e.degrees] at eq
  exact hxy (reciprocal_injective (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') eq))

lemma EdgeResidual.support_card (e : EdgeResidual W U) : W.sum.toFinset.card=3 := by
  have low : ∑ _i ∈ W.sum.toFinset, 2 ≤ ∑ i ∈ W.sum.toFinset, W.sum.count i :=
    Finset.sum_le_sum (fun _ hi => e.at_least_two (Multiset.mem_toFinset.mp hi))
  rw [Finset.sum_const,smul_eq_mul,
    Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr),edge_volume e.sw] at low
  have := e.cap
  have := e.many
  omega

lemma EdgeResidual.degree_two (e : EdgeResidual W U) {i : ℕ} (hi : i∈W.sum) :
    (neighbors W i).card=2 := by
  rw [neighbor_degree e.sw]
  apply le_antisymm _ (e.at_least_two hi)
  by_contra! gt
  have h : ∑ _i ∈ W.sum.toFinset, 2 < ∑ i ∈ W.sum.toFinset, W.sum.count i :=
    Finset.sum_lt_sum (fun _ hm => e.at_least_two (Multiset.mem_toFinset.mp hm))
      ⟨i,Multiset.mem_toFinset.mpr hi,gt⟩
  rw [Finset.sum_const,smul_eq_mul,e.support_card,
    Multiset.sum_count_eq_card (fun _ => Multiset.mem_toFinset.mpr),edge_volume e.sw] at h
  have := e.cap
  omega

end D7.RowRec
