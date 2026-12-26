import D7.RowRecHits

/-!
# Recovering each nonzero coordinate level

At a fixed label, the mixed equations start at the first positive
power of that coordinate. Vandermonde inversion over its distinct
positive values isolates every level, without dividing by zero.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma level_cons (W : Side) (c : Row) (a v : ℕ) (z : Vector) (i : ℕ) :
    rowMoment (level (c ::ₘ W) a v) z i =
      (if v=c.count a then (form z c)^i else 0) + rowMoment (level W a v) z i := by
  unfold level
  by_cases hv : v=c.count a
  · rw [Multiset.filter_cons_of_pos (p:=fun c : Row => v=c.count a) (a:=c) _ hv,
      rowMoment_cons,ite_eq_left hv]
  · rw [Multiset.filter_cons_of_neg (p:=fun c : Row => v=c.count a) (a:=c) _ hv,
      ite_eq_right hv,zero_add]

lemma mixed_levels (W : Side) (a : ℕ) (z : Vector) (i n : ℕ) (S : Finset ℕ)
    (hs : ∀ c∈W, a∈c → c.count a∈S) :
    mixed W (coordinate a) z (n+1) i =
      ∑ v ∈ S, (v:ℚ)^(n+1)*rowMoment (level W a v) z i := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,level,rowMoment,moment]
  | cons c W ih =>
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,form_coordinate,
      ih (fun d hd => hs d (Multiset.mem_cons.mpr (Or.inr hd)))]
    simp only [level_cons,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq']
    by_cases hc : c.count a∈S
    · rw [ite_eq_left hc]
    · have hm : a∉c := fun ha => hc (hs c (Multiset.mem_cons.mpr (Or.inl rfl)) ha)
      rw [ite_eq_right hc,Multiset.count_eq_zero.mpr hm,Nat.cast_zero,zero_pow (by omega),
        zero_mul]

lemma level_cost (W : Side) (a : ℕ) {v : ℕ} (hv : v∈multiplicities W a) :
    (multiplicities W a).toFinset.card+(level W a v).card ≤ (hits W a).card+1 := by
  let L := multiplicities W a
  have hm : v∈L.toFinset := Multiset.mem_toFinset.mpr hv
  have hs := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [←Finset.add_sum_erase L.toFinset _ hm] at hs
  have lower : (L.toFinset.erase v).card ≤ ∑ p ∈ L.toFinset.erase v, L.count p := by
    simpa using Finset.sum_le_sum (s:=L.toFinset.erase v) (f:=fun _ => (1:ℕ))
      (g:=fun p => L.count p) (fun p hp =>
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hp).2))
  rw [Finset.card_erase_of_mem hm] at lower
  rw [←mult_level W a v (mult_pos hv),←mult_card]
  change L.toFinset.card + L.count v ≤ L.card+1
  omega

lemma level_support (W : Side) (a : ℕ) :
    ∀ c∈W, a∈c → c.count a∈(multiplicities W a).toFinset := by
  intro c hc ha
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hits_mem.mpr ⟨hc,ha⟩,rfl⟩)

variable {W U : Side} {h a v : ℕ}

lemma Below.level_moment (low : Below W U h) (len : (hits W a).card+1<h)
    (hv : v∈multiplicities W a) (z : Vector) (i : ℕ) (hi : i≤(level W a v).card) :
    rowMoment (level W a v) z i = rowMoment (level U a v) z i := by
  let S := (multiplicities W a).toFinset
  let d := fun b => rowMoment (level W a b) z i-rowMoment (level U a b) z i
  have hs : ∀ c∈U, a∈c → c.count a ∈ S := by
    unfold S
    rw [low.sparse len]
    exact level_support U a
  have cost : S.card+(level W a v).card<h := (level_cost W a hv).trans_lt len
  have eq (n : ℕ) (hn : n<S.card) : ∑ b ∈ S, (b:ℚ)^n * ((b:ℚ)*d b)=0 := by
    have hm := low.mixed (coordinate a) z (n+1) i (by omega) (by omega)
    rw [mixed_levels _ _ _ _ _ S (level_support W a),mixed_levels _ _ _ _ _ S hs] at hm
    rw [←sub_eq_zero,←Finset.sum_sub_distrib] at hm
    refine Eq.trans (Finset.sum_congr rfl ?_) hm
    intro b _
    unfold d
    rw [pow_succ,mul_assoc,mul_assoc,←mul_sub,←mul_sub]
  have hz := vandermonde_at S (fun b => (b:ℚ)*d b) eq v (Multiset.mem_toFinset.mpr hv)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (mult_pos hv).ne'))

theorem Below.level_eq (low : Below W U h) (len : (hits W a).card+1<h)
    (hv : v∈multiplicities W a) : level W a v=level U a v := by
  have he : (level W a v).card=(level U a v).card := by
    rw [←mult_level W _ _ (mult_pos hv),←mult_level U _ _ (mult_pos hv),low.sparse len]
  apply separate_rows
  intro r
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,he]
  · intro j _ hj
    rw [Multiset.card_map] at hj
    exact low.level_moment len hv _ j hj

theorem Below.hit_common (low : Below W U h) (len : (hits W a).card+1<h)
    {c : Row} (hc : c ∈ W) (ha : a ∈ c) : c ∈ U := by
  have hv : c.count a ∈ multiplicities W a :=
    Multiset.mem_toFinset.mp (level_support W a c hc ha)
  have h : c ∈ level W a (c.count a) := Multiset.mem_filter.mpr ⟨hc,rfl⟩
  rw [low.level_eq len hv] at h
  exact (Multiset.mem_filter.mp h).1

end D7.RowRec
