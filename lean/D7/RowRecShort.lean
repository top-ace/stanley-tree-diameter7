import D7.RowRecTests

/-!
# Actual rows of sizes one and two

Single labels are read from the aggregate. Mixed quadratic moments count
unordered pairs; equal labels contribute a diagonal correction. When only
the reciprocal square sum is available it still determines the quadratic
form on the first two reciprocal directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma singles_sum (W : Side) (sw : rowsOf 1 W) :
    W.sum.map (fun a => ({a} : Row)) = W := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    have hc := sw c (Multiset.mem_cons.mpr (Or.inl rfl))
    obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp hc
    rw [Multiset.sum_cons,Multiset.map_add,
      ih (fun c hc => sw c (Multiset.mem_cons.mpr (Or.inr hc))),
      Multiset.map_singleton,Multiset.singleton_add]

lemma Below.singles {W U : Side} {h : ℕ} (low : Below W U h) (hh : 2≤h)
    (sw : rowsOf 1 W) (su : rowsOf 1 U) : W=U := by
  rw [←singles_sum W sw,←singles_sum U su,low.aggregate hh]

lemma pair_labels {a b : ℕ} {c : Row} (hc : c.card=2) (hne : a≠b)
    (ha : a ∈ c) (hb : b ∈ c) : c={a,b} := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at hc
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (by omega : s.card=1)
  have he : b=x := by simpa [hne.symm] using hb
  rw [he]; rfl

lemma diagonal_bound {a : ℕ} {c : Row} (hc : c.card=2) (hn : c≠{a,a}) : c.count a≤1 := by
  by_contra! h
  have he := Multiset.count_eq_card.mp (show c.count a=c.card by
    have := Multiset.count_le_card a c; omega)
  obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp hc
  exact hn (by rw [he x (by simp) |>.symm,he y (by simp) |>.symm])

lemma pair_entry (a b : ℕ) (c : Row) (hc : c.card=2) :
    (c.count a:ℚ)*(c.count b:ℚ) =
      (if a=b then (c.count a:ℚ) else 0) +
        (if a=b then 2 else 1)*(if ({a,b}:Row)=c then 1 else 0) := by
  by_cases h : c=({a,b}:Row)
  · subst c
    by_cases e : a=b
    · subst b
      norm_num [Multiset.count_cons]
    · simp [e,Ne.symm e]
  rw [ite_eq_right (Ne.symm h),mul_zero,add_zero]
  by_cases e : a=b
  · subst b
    have hl := diagonal_bound hc h
    rcases (show c.count a=0 ∨ c.count a=1 by omega) with he|he <;> simp [he]
  · rw [ite_eq_right e]
    by_cases ha : a∈c
    · have hb : b∉c := fun hb => h (pair_labels hc e ha hb)
      rw [Multiset.count_eq_zero.mpr hb,Nat.cast_zero,mul_zero]
    · rw [Multiset.count_eq_zero.mpr ha,Nat.cast_zero,zero_mul]

lemma pair_incidence (W : Side) (sw : rowsOf 2 W) (a b : ℕ) :
    mixed W (coordinate a) (coordinate b) 1 1 =
      (if a=b then rowMoment W (coordinate a) 1 else 0) +
        (if a=b then 2 else 1)*(W.count ({a,b}:Row):ℚ) := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,rowMoment,moment]
  | cons c W ih =>
    have he := ih (fun d hd => sw d (Multiset.mem_cons.mpr (Or.inr hd)))
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,he,pow_one,pow_one,rowMoment_cons,
      pow_one,form_coordinate,form_coordinate,pair_entry a b c (sw _ (by simp)),
      Multiset.count_cons,Nat.cast_add]
    split_ifs <;> push_cast <;> ring

theorem Below.pairs {W U : Side} {h : ℕ} (low : Below W U h) (hh : 3≤h)
    (sw : rowsOf 2 W) (su : rowsOf 2 U) : W=U := by
  apply Multiset.ext'
  intro c
  by_cases hc : c.card=2
  · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp hc
    have he := low.mixed (coordinate a) (coordinate b) 1 1 (by decide) hh
    rw [pair_incidence W sw,pair_incidence U su,low _ 1 (by decide) (by omega)] at he
    exact Nat.cast_injective (R:=ℚ)
      (mul_left_cancel₀ (by split <;> norm_num) (add_left_cancel he))
  · rw [Multiset.count_eq_zero.mpr (fun hm => hc (sw c hm)),
      Multiset.count_eq_zero.mpr (fun hm => hc (su c hm))]

lemma tests_two {z : Vector} (hz : z∈tests 2) :
    ∃ a b : ℚ, z=fun i => a+b*reciprocal i := by
  apply Submodule.span_induction (R:=ℚ)
    (p:=fun z _ => ∃ a b : ℚ, z=fun i => a+b*reciprocal i) _ _ _ _ hz
  · rintro _ ⟨i,rfl⟩
    rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
    · exact ⟨1,0,by funext k; simp [reciprocalPower,h]⟩
    · exact ⟨0,1,by funext k; simp [reciprocalPower,h]⟩
  · exact ⟨0,0,by funext k; simp⟩
  · rintro _ _ _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by funext k; simp; ring⟩
  · rintro t _ _ ⟨a,b,rfl⟩
    exact ⟨t*a,t*b,by funext k; simp; ring⟩

lemma reciprocal_square (W : Side) (sw : rowsOf 2 W) (a b : ℚ) :
    rowMoment W (fun i => a+b*reciprocal i) 2 =
      W.card*(2*a)^2 + 4*a*b*rowMoment W reciprocal 1 + b^2*rowMoment W reciprocal 2 := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment]
  | cons c W ih =>
    have hc := sw c (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [rowMoment_cons,form_linear (fun _ => a) reciprocal,form_const,hc,
      ih (fun d hd => sw d (Multiset.mem_cons.mpr (Or.inr hd))),
      rowMoment_cons c W reciprocal 1,rowMoment_cons c W reciprocal 2,Multiset.card_cons]
    push_cast
    ring

theorem weak_restriction {W U : Side} {h p : ℕ} (hh : 2≤h) (hp : 0<p)
    (sw : rowsOf p W) (su : rowsOf p U) (card : W.card=U.card) (low : Below W U h)
    (high : 3≤p → W.map N=U.map N)
    (two : p=2 → rowMoment W reciprocal 2=rowMoment U reciprocal 2) :
    ∀ z∈tests p, rowMoment W z h=rowMoment U z h := by
  intro z hz
  rcases (show p=1 ∨ p=2 ∨ 3≤p by omega) with rfl|rfl|ge
  · rw [low.singles hh sw su]
  · by_cases h₂ : h=2
    · obtain ⟨a,b,rfl⟩ := tests_two hz
      rw [h₂,reciprocal_square W sw,reciprocal_square U su,card,
        low reciprocal 1 (by decide) hh,two rfl]
    · rw [low.pairs (by omega) sw su]
  · rw [rowMoment,rowMoment,records_test sw su (high ge) hz]

end D7.RowRec
