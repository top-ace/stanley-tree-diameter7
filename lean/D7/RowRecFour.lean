import D7.RowRecFourCuts

/-!
# Recovery of four rows from their first two moments and monic records

Once all labels use the same two-against-two cut, a preferred label
fixes the orientation of every other column. If it has equal counts,
all other shared entries have equal counts by its choice.
-/

noncomputable section
namespace D7.RowRec

variable {p i k : ℕ} {a b c d r s t u : Row}

lemma Pivot.matches (q : Pivot p i a b c d r s t u) (ha : k∈a) :
    a.count k=t.count k := by
  have hb := q.common_cut ha
  apply Nat.cast_injective (R:=ℚ)
  change col a k=col t k
  rcases q.sq.head_pair ha hb with ⟨h,_⟩|⟨h₁,h₂⟩
  · exact h
  have he := q.cross k
  rw [←h₁,←h₂] at he
  have prod : (col a i-col b i)*(col a k-col b k)=0 := by linear_combination he
  rcases mul_eq_zero.mp prod with hx|hy
  · have eq := q.prefer (Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp hx))
    rw [←h₂,col,col,eq a (by simp [four]) b (by simp [four]) k ha hb]
  · exact (sub_eq_zero.mp hy).trans h₂

lemma Pivot.impossible (q : Pivot p i a b c d r s t u) : False := by
  have he : a=t := by
    apply Multiset.eq_of_le_of_card_le
    · apply Multiset.le_iff_count.mpr
      intro k
      by_cases ha : k∈a
      · exact (q.matches ha).le
      · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
    · rw [q.sq.data.rw a (by simp [four]),q.sq.data.ru t (by simp [four])]
  exact q.sq.data.separate a (by simp [four]) (by rw [he]; simp [four])

lemma FourData.impossible {W U : Side} (e : FourData p W U) (hp : 0<p) : False := by
  obtain ⟨a,b,c,d,i,rfl,ha,hb,pref⟩ := e.choose hp
  obtain ⟨r,s,t,u,rfl,ar,bs,ct,du⟩ := match_four e.same
  have q : Square p a b c d r s t u := ⟨e,ar,bs,ct,du⟩
  rcases q.head_pair ha hb with ⟨x,y⟩|⟨x,y⟩
  · exact Pivot.impossible ⟨q,ha,hb,x,y,pref⟩
  · exact Pivot.impossible ⟨q.swap,ha,hb,x,y,by rw [←four_swap a b c d]; exact pref⟩

theorem four_rows {W U : Side} (hp : 0<p) (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) (low : Below W U 3) (cap : W.card≤4) : W=U := by
  have sr : rowsOf p (W-U) := fun c hc =>
    sw c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  have st : rowsOf p (U-W) := fun c hc =>
    su c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  have bound := (Multiset.card_le_card (Multiset.sub_le_self W U)).trans cap
  rcases eq_or_lt_of_le bound with eq|lt
  · exact False.elim (FourData.impossible
      ⟨eq,sr,st,cancel_records same,low.cancel,fun _ h => no_common h⟩ hp)
  · have he := few_rows (by decide : 2≤3) hp sr (cancel_records same) low.cancel
      (Or.inl (by omega))
    have h₁ := Multiset.sub_add_inter W U
    have h₂ := Multiset.sub_add_inter U W
    rw [he,Multiset.inter_comm] at h₁
    exact h₁.symm.trans h₂

def minimumRows (h : ℕ) : ℕ := if h=2 then 3 else if h=3 then 5 else 2*h-2

theorem isolated_minimum {A B U V : Side} {h : ℕ}
    (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (same : profile A=profile U)
    (low : ∀ z, earlier z A U h) (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (onSize : p∈moving (profile A) (differences A U h)) :
    minimumRows h≤(profile A).count p := by
  have he := isolated hh pos same low data off onSize
  by_cases h₃ : h=3
  · subst h
    have high := (activated hh pos low onSize).2 (by decide)
    by_contra! small
    apply group_off (h:=3) _ onSize
    apply four_rows (by omega) (group_rows A p) (group_rows U p) (data.residual off high)
      (group_below low p)
    rw [group_card]
    change (profile A).count p<5 at small
    omega
  · unfold minimumRows
    split_ifs <;> omega

end D7.RowRec
