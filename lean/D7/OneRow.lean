import D7.LogDegree

/-!
# The exceptional sign cannot be caused by several remaining rows

The comparison is over rational test points. A finite nonzero limit
of a ratio of powers forces the exponents to coincide. Every surviving
row contributes at least one to the limiting coefficient, so a putative
identity leaves just one row.
-/

noncomputable section
open Filter
open scoped Classical Topology
namespace D7.Ratio

lemma ratio_zero {n m : ℕ} (h : n<m) :
    Tendsto (fun t : ℚ => t^n/t^m) atTop (𝓝 0) := by
  have he := (tendsto_inv_atTop_zero (𝕜:=ℚ)).comp
    (tendsto_pow_atTop (n:=m-n) (by omega))
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℚ)] with t ht
  change (t^(m-n))⁻¹ = t^n/t^m
  rw [pow_sub₀ _ ht.ne' h.le,mul_inv_rev,inv_inv,div_eq_mul_inv]

lemma ratio_one {n m : ℕ} {c : ℚ} (hc : c≠0)
    (h : Tendsto (fun t : ℚ => t^n/t^m) atTop (𝓝 c)) : n=m ∧ c=1 := by
  rcases lt_trichotomy n m with lt|rfl|gt
  · exact False.elim (hc (tendsto_nhds_unique h (ratio_zero lt)))
  · refine ⟨rfl,tendsto_nhds_unique h ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℚ)] with t ht
    simp [ht.ne']
  · have hz := h.mul (ratio_zero gt)
    have ho : Tendsto (fun t : ℚ => t^n/t^m*(t^m/t^n)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℚ)] with t ht
      field_simp
    have e := tendsto_nhds_unique hz ho
    simp at e

lemma raise (r : ℚ → ℚ) (c l : ℚ) (h : Tendsto (fun t => t*r t) atTop (𝓝 c)) :
    Tendsto (fun t => (l+t)*r t) atTop (𝓝 c) := by
  have h₁ : Tendsto (fun t : ℚ => l/t+1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=l)).div_atTop
      (tendsto_id (α:=ℚ) (x:=atTop))).add_const 1
  have hh := h₁.mul h
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℚ)] with t ht
  field_simp

variable {I : Type} (s : Finset I) (r : I → ℚ → ℚ) (l : ℚ)

def vanish (m n : ℕ) : Prop :=
  ∀ᶠ t : ℚ in atTop, 1-t^n + t^m*(l+t)*∑ i ∈ s, r i t = 0

theorem only_one {m n : ℕ} (hm : 0<m) (hn : 0<n)
    (low : ∀ i ∈ s, ∃ c : ℚ, 1≤c ∧ Tendsto (fun t => t*r i t) atTop (𝓝 c))
    (bad : vanish s r l m n) : n=m ∧ ∃ i, s={i} := by
  have nonempty : s.Nonempty := by
    by_contra! he
    obtain ⟨t,ht,h⟩ := ((eventually_gt_atTop (1:ℚ)).and bad).exists
    have hgt : 1<t^n := one_lt_pow₀ ht hn.ne'
    rw [he,Finset.sum_empty,mul_zero,add_zero] at h
    exact hgt.ne (sub_eq_zero.mp h)
  choose! c hc using low
  have A : (s.card:ℚ) ≤ ∑ i ∈ s, c i := by
    simpa using Finset.sum_le_sum (s:=s) (f:=fun _ => (1:ℚ)) (fun i hi => (hc i hi).1)
  have hpos : (0:ℚ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have lim := tendsto_finsetSum s (fun i hi => raise (r i) _ l (hc i hi).2)
  have hzero := (tendsto_const_nhds (x:=(1:ℚ))).div_atTop (tendsto_pow_atTop hm.ne')
  have target : Tendsto (fun t : ℚ => t^n/t^m) atTop (𝓝 (∑ i ∈ s, c i)) := by
    have e := hzero.add lim
    rw [zero_add] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop (0:ℚ),bad] with t ht eq
    rw [←Finset.mul_sum]
    field_simp
    linear_combination eq
  obtain ⟨he,hs⟩ := ratio_one (hpos.trans_le A).ne' target
  have hle : s.card ≤ 1 := by exact_mod_cast A.trans hs.le
  exact ⟨he,Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr nonempty))⟩

end D7.Ratio
