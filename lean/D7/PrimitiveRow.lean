import D7.RowRecFormal

/-!
# A primitive direction from any two different rows with equal N

At the greatest reciprocal occurring in either row, the other polynomial
and its derivative are strictly positive. The derivative is unchanged by
removing the constant, so the extremal reciprocal has multiplicity one.
-/
noncomputable section
open Polynomial
namespace D7.Lock
open RowRec

lemma add_label (i : ℕ) (c : Row) :
    monicRow (i ::ₘ c)=(X-C (reciprocal i))*monicRow c := by simp [monicRow]

lemma beyond {c : Row} {z : ℚ} (h : ∀ i ∈ c, reciprocal i < z) :
    0 < eval z (monicRow c) ∧ 0 ≤ eval z (derivative (monicRow c)) ∧
      (c≠0 → 0 < eval z (derivative (monicRow c))) := by
  induction c using Multiset.induction_on with
  | empty => simp [monicRow]
  | cons i c ih =>
    obtain ⟨v,d,_⟩ := ih (fun k hk => h k (Multiset.mem_cons_of_mem hk))
    have f := sub_pos.mpr (h i (Multiset.mem_cons_self ..))
    simp only [add_label,derivative_mul,derivative_X_sub_C,one_mul,eval_mul,eval_add,
      eval_sub,eval_X,eval_C]
    have p := add_pos_of_pos_of_nonneg v (mul_nonneg f.le d)
    exact ⟨mul_pos f v,p.le,fun _ => p⟩

lemma simple {c d : Row} {i : ℕ} (h : N c=N d) (hne : c≠d) (hd : d≠0)
    (hi : i ∈ c) (top : ∀ j ∈ d, reciprocal j ≤ reciprocal i) :
    c.count i=1 ∧ d.count i=0 := by
  have dis : i ∉ d := fun h' => hne (shared_root h hi h')
  have lt (j : ℕ) (hj : j ∈ d) : reciprocal j < reciprocal i := by
    apply lt_of_le_of_ne (top j hj)
    intro he
    have hij : j=i := Nat.cast_injective (inv_injective he : (j:ℚ)=(i:ℚ))
    exact dis (hij ▸ hj)
  obtain ⟨r,hr⟩ := N_difference h
  have hdif : derivative (monicRow c)=derivative (monicRow d) := by
    rw [←sub_eq_zero,←derivative_sub,hr,derivative_C]
  have po := (beyond lt).2.2 hd
  rw [←hdif] at po
  obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [Multiset.count_cons_self,Multiset.count_eq_zero.mpr dis]
  have e : i ∉ a := by
    intro hh
    simp [add_label,derivative_mul,row_root hh] at po
  simp [Multiset.count_eq_zero.mpr e]

lemma separated {c d : Row} (h : N c=N d) (hne : c≠d)
    (hc : c≠0) (hd : d≠0) :
    (∃ i, c.count i=1 ∧ d.count i=0) ∨ (∃ i, d.count i=1 ∧ c.count i=0) := by
  have ne : c+d≠0 := by simp [hc]
  obtain ⟨i,hi,hm⟩ := Multiset.exists_max_image reciprocal ne
  rcases Multiset.mem_add.mp hi with k|k
  · exact .inl ⟨i,simple h hne hd k (fun j hj => hm j (Multiset.mem_add.mpr (.inr hj)))⟩
  exact .inr ⟨i,simple h.symm (Ne.symm hne) hc k (fun j hj => hm j (Multiset.mem_add.mpr (.inl hj)))⟩

end D7.Lock
