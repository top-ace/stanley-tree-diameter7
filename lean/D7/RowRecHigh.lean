import D7.RowRecCosts

/-!
# A genuine first change has order at most four

The high-order budget leaves one active size on the smaller side and
a thin position elsewhere. The latter supplies the degree gap needed
to apply the common-factor Rolle obstruction.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

lemma pair_count_upper (L : Multiset ℕ) {p q : ℕ} (ne : p≠q) :
    L.count p+L.count q ≤ L.card := by
  have h := subset_cost L {p,q}
  rwa [Finset.sum_pair ne] at h

variable {A B U V : Side} {h : ℕ}

theorem DifferentData.exclude_high (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) : h<5 := by
  by_contra! high
  let d := A.card-h
  have hm := o.upper
  have hd : 1≤d := by unfold d; omega
  obtain ⟨lt,_,_,gap,small⟩ := D7.Bounds.high_orders high hd (e.high_cost o data)
  have smallA : A.card<2*h-2 := by unfold d at small; omega
  have w := e.family o
  obtain ⟨p,hp⟩ := w.moving_left
  have hq : h≤(profile B).count p := by
    by_contra! hs
    have h₀ := short_group e.right o.lowB hs
    have cost := (isolated o.lower e.positiveA e.left o.lowA data h₀ hp).2
    have upper := Multiset.count_le_card p (profile A)
    rw [profile_card] at upper
    omega
  have hc := w.thin_count
  rw [profile_card,Nat.div_eq_of_lt lt,Nat.sub_zero] at hc
  obtain ⟨q,hthin⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hc)
  have large := e.thin_size o data hthin
  have hA := moving_cost (fun z => (w.valid z).left) hp
  have ne : p≠q := by
    intro he
    subst q
    exact (not_lt_of_ge hA) (Finset.mem_filter.mp hthin).2
  have bound := pair_count_upper (profile B) ne
  rw [profile_card] at bound
  exact e.common_high o hp (by rw [group_card]; exact hq) gap (by unfold d at gap; omega)

theorem DifferentData.low_alternative (e : DifferentData A B U V)
    (data : Weak (A+B) (U+V)) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨
      ∃ h, (h=2 ∨ h=3 ∨ h=4) ∧ ChangeOrder A B U V h := by
  rcases e.cases with he | ⟨k,o⟩
  · exact Or.inl he
  · have := e.exclude_high o data
    have := o.lower
    exact Or.inr ⟨k,by omega,o⟩

end D7.RowRec
