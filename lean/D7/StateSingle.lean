import D7.StateBlendRead
import D7.StarProduct

/-!
# One affected centre and the empty zero forest

The affected type identifies the only nontrivial head. The normal
star product then gives its zero rows, even if one centre has
effective degree zero.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

lemma Matched.centre (m : Matched s u) : centreType s = centreType u := by
  refine Prod.ext ?_ m.head
  change Trunk.degree s = Trunk.degree u
  have e := m.rate
  unfold effective at e
  rw [direct_total,direct_total,zero_widths,zero_widths,m.dark]
  omega

lemma match_of_type {s u : Side} (h : centreType s = centreType u)
    (hd : zeroRows s = zeroRows u) : Matched s u := by
  have e : Trunk.degree s = Trunk.degree u := congrArg Prod.fst h
  rw [direct_total,direct_total,zero_widths,zero_widths,hd] at e
  exact ⟨congrArg Prod.snd h,by unfold effective; omega,hd⟩

lemma no_affects (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s=0) (ht : zeroRows t=0) : zeroRows u=0 ∧ zeroRows w=0 := by
  have e := packet_weights m h
  have a := congrArg Multiset.card e
  simp [widths,hs,ht] at a
  exact ⟨Multiset.card_eq_zero.mp (by omega),Multiset.card_eq_zero.mp (by omega)⟩

lemma single_affect (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    (centreType s = centreType u ∧ zeroRows w = 0) ∨
    (centreType s = centreType w ∧ zeroRows u = 0) := by
  have e := affected_eq m h
  by_cases hu : zeroRows u=0 <;> by_cases hw : zeroRows w=0 <;>
    simp [affected,hs,ht,hu,hw] at e ⊢
  · exact e
  · exact e

lemma F_empty (d : ℕ) :
    RowRec.F d RowRec.curve 0 = 1 := by
  have e : RowRec.full RowRec.curve 0 = 1 := by simp [RowRec.full,RowRec.product]
  rw [RowRec.F,e,RowRec.transform_apply]
  rw [Polynomial.sum_def,Finset.sum_eq_single_of_mem 0 (by simp [Polynomial.mem_support_iff])]
  · simp [RowRec.rising]
  intro i _ hi
  simp [Polynomial.coeff_one,hi]

lemma single_read (m : Match s t u w) (h : bothLit s t)
    (ht : zeroRows t=0) (hw : zeroRows w=0) (e : centreType s=centreType u) :
    Matched s u := by
  have hd : Trunk.leaves s = Trunk.leaves u := congrArg Prod.snd e
  obtain ⟨hu,hv⟩ := (recognize m).mp h
  have f := Hub.positive_product RowRec.curve m h.1 h.2 hu hv
  rw [ht,hw,F_empty,F_empty,mul_one,mul_one,hd] at f
  exact match_of_type e (RowRec.known_head _ f)

theorem single_match (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    (Matched s u ∧ zeroRows w = 0) ∨ (Matched s w ∧ zeroRows u = 0) := by
  rcases single_affect m h hs ht with ⟨e,k⟩|⟨e,k⟩
  · exact .inl ⟨single_read m h ht k e,k⟩
  exact .inr ⟨single_read (Zero.exchange_right m) h ht k e,k⟩

lemma single_rows (m : Match s t u w) (h : bothLit s t)
    (hs : zeroRows s ≠ 0) (ht : zeroRows t = 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w := by
  rcases single_match m h hs ht with ⟨e,k⟩|⟨e,k⟩
  · rw [ht,e.dark,k]
  rw [ht,e.dark,k,zero_add,add_zero]

theorem zero_rows_except_bare (m : Match s t u w) (h : bothLit s t)
    (hc : zeroRows s ≠ 0 → zeroRows t ≠ 0 → 0 < effective s ∧ 0 < effective t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w := by
  by_cases hs : zeroRows s=0
  · by_cases ht : zeroRows t=0
    · obtain ⟨hu,hw⟩ := no_affects m h hs ht
      rw [hs,ht,hu,hw]
    rw [add_comm]
    exact single_rows (Zero.exchange_left m) ⟨h.2,h.1⟩ ht hs
  by_cases ht : zeroRows t=0
  · exact single_rows m h hs ht
  exact regular_zero_rows m h (hc hs ht).1 (hc hs ht).2

end D7.State

