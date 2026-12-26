import D7.ZeroFreeJoin

/-!
# Specializing the free-moment identity at s = 0

Keep s indeterminate until the common factor has been cancelled.
Since both zero-child lists are nonempty, every correction then
vanishes at zero, including the joint term.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K L : Type} [CommRing K] [CommRing L]

lemma map_rowForm (f : K →+* L) (s : K) (c : Row) :
    (rowForm s c).map f = rowForm (f s) c := by
  induction c using Multiset.induction_on with
  | empty => simp [rowForm]
  | cons i c ih =>
    rw [rowForm,Multiset.map_cons,Multiset.prod_cons,← rowForm,Polynomial.map_mul,ih]
    simp [rowForm,linearTip]

lemma map_rowMean (f : K →+* L) (s : K) (μ : ℕ → K) (c : Row) :
    f (rowMean s μ c) = rowMean (f s) (f ∘ μ) c := by
  rw [rowMean,Hub.natural f μ (f ∘ μ) (fun _ => rfl),map_rowForm]
  rfl

lemma map_means (f : K →+* L) (s : K) (μ : ℕ → K) (a : Trunk.Side) :
    f (meanProduct s μ a) = meanProduct (f s) (f ∘ μ) a := by
  simp [meanProduct,map_multiset_prod,Function.comp_def,map_rowMean]

lemma unit_lift {μ : ℕ → K} (hm : unitMoments μ) : unitMoments (C ∘ μ) := by
  simp [unitMoments,hm.1,hm.2]

lemma free_at_zero (μ : ℕ → K) {a b : Trunk.Side} (ha : widths a ≠ 0) (hb : widths b ≠ 0) :
    dropE K (freeInvariant X (C ∘ μ) a b) =
      meanProduct 0 μ a * meanProduct 0 μ b := by
  have l : (widths a).card ≠ 0 := mt Multiset.card_eq_zero.mp ha
  have r : (widths b).card ≠ 0 := mt Multiset.card_eq_zero.mp hb
  have h : (widths a).card+(widths b).card-1 ≠ 0 := by omega
  have e : dropE K ∘ C ∘ μ = μ := funext fun _ => dropE_C _
  simp only [freeInvariant,map_add,map_sub,map_mul,map_means,dropE_X,e,
    momentWeight,jointWeight,map_pow,map_neg,neg_zero,zero_pow l,zero_pow r,zero_pow h,
    zero_mul,sub_zero,add_zero]

theorem mean_invariant [IsDomain K] {a b c d : Trunk.Side} (m : Trunk.Match a b c d)
    (e : Aligned a b c d) (n : nu a b = 2) {μ : ℕ → K} (hm : unitMoments μ) :
    meanProduct 0 μ a * meanProduct 0 μ b = meanProduct 0 μ c * meanProduct 0 μ d := by
  obtain ⟨_,_,ha,hb⟩ := (nu_two a b).mp n
  have hc : widths c ≠ 0 := by rwa [← e.sizesA]
  have hd : widths d ≠ 0 := by rwa [← e.sizesB]
  have l := Multiset.card_pos.mpr ha
  have r := Multiset.card_pos.mpr hb
  have k := free_invariant X (C ∘ μ) X_ne_zero (unit_lift hm) m e (by omega)
  rw [← free_at_zero μ ha hb, ← free_at_zero μ hc hd,k]

lemma empty_mean {μ : ℕ → K} (hm : unitMoments μ) (s : K) : rowMean s μ 0 = 1 := by
  simpa [rowMean,rowForm,hm.1] using Hub.on_power μ 0

lemma empty_defect {μ : ℕ → K} (hm : unitMoments μ) (s : K) : rowDefect s μ 0 = 0 := by
  rw [rowDefect,empty_mean hm]
  simp [rowForm]

lemma terminal_kills {μ : ℕ → K} (hm : unitMoments μ) (s : K)
    {a : Trunk.Side} (h : direct a ≠ 0) : defectProduct s μ a = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hi
  obtain ⟨hb,hr⟩ := Multiset.mem_filter.mp hb
  obtain ⟨hb,hn⟩ := Multiset.mem_filter.mp hb
  have hl : label b ≠ 0 := by
    intro he
    exact hn (by rw [simple_eq hr,he,Multiset.replicate_zero])
  have he : 0 ∈ brightRows a := Multiset.mem_map.mpr
    ⟨tag b,Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨hb,hl⟩,rfl⟩,hr⟩
  obtain ⟨r,eq⟩ := Multiset.exists_cons_of_mem he
  rw [defectProduct,eq,Multiset.map_cons,Multiset.prod_cons,empty_defect hm s,zero_mul]

lemma both_terminals {μ : ℕ → K} (hm : unitMoments μ) (s : K)
    {a b : Trunk.Side} (ha : direct a ≠ 0) (hb : direct b ≠ 0) :
    freeInvariant s μ a b = meanProduct s μ a * meanProduct s μ b := by
  simp [freeInvariant,centredMoment,terminal_kills hm s ha,terminal_kills hm s hb]

end D7.Zero
