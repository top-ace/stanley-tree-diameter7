import D7.CumulantDetect

/-! # Independence on the incidence kernel, in all orders at least two -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j : ℕ} {K : ℕ → Row → Laurent}

lemma Balance.peel {a : Tag} (e : Balance j K (a ::ₘ A) (a ::ₘ B)) : Balance j K A B := by
  have he := e.eq
  rw [FD.total_cons,FD.total_cons] at he
  have hi := e.i
  rw [←Multiset.singleton_add,←Multiset.singleton_add,incidence_add,incidence_add] at hi
  refine ⟨e.len,e.law,?_,add_left_cancel hi,add_left_cancel he⟩
  intro b hb
  apply e.lay
  rcases Multiset.mem_add.mp hb with h|h
  · exact Multiset.mem_add.mpr (.inl (Multiset.mem_cons_of_mem h))
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem h))

theorem Balance.unique (e : Balance j K A B) : A=B := by
  induction A using Multiset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases c : ∃ a∈A, a∈B
    · obtain ⟨a,ha,hb⟩ := c
      obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨B',rfl⟩ := Multiset.exists_cons_of_mem hb
      exact congrArg (Multiset.cons a) (ih A' (Multiset.lt_cons_self _ _) e.peel)
    have diff (a : Tag) (ha : a∈A+B) : A.count a≠B.count a := by
      intro h
      rcases Multiset.mem_add.mp ha with l|r
      · exact c ⟨a,l,Multiset.count_pos.mp (h ▸ Multiset.count_pos.mpr l)⟩
      exact c ⟨a,Multiset.count_pos.mp (h.symm ▸ Multiset.count_pos.mpr r),r⟩
    have z : A+B=0 := Multiset.eq_zero_of_forall_notMem (fun _ => e.reduced diff)
    obtain ⟨a,b⟩ : A=0 ∧ B=0 := by simpa using z
    exact a.trans b.symm

lemma slice_layer {A : Bag} (h : ∀ a∈A, 0<a.1 ∧ valid a.2) (j : ℕ) : Layer j (slice j A) := by
  intro a ha
  obtain ⟨b,hb,r,le,l⟩ := picked ha
  exact ⟨(h b hb).1.trans_eq r.symm,fun i hi => (h b hb).2 i (Multiset.mem_of_le le hi),l⟩

theorem nonzero (law : Laws K) (h : ∀ a∈A+B, 0<a.1 ∧ valid a.2)
    (data : Good A B) (first : First j A B) :
    FD.delta (slice j A) (slice j B) K≠0 := by
  intro hz
  have l : 2≤j := le_of_not_gt fun b => first.2 (data.low _ b)
  have m : Layer j (slice j A+slice j B) := by
    rw [←Deck.plus]; exact slice_layer h j
  have hi : incidence (slice j A)=incidence (slice j B) := by
    cases j with
    | zero => omega
    | succ n => exact data.all_incidence n
  exact first.2 (Balance.unique ⟨l,law,m,hi,sub_eq_zero.mp hz⟩)

end D7.Pole
