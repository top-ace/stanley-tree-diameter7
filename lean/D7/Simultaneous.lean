import D7.RowLimits

/-!
# A single rational test point for the entire product

The first choice makes the limiting ratios positive and avoids
the exceptional identity if all rows have one of the two largest
sizes. The same second parameter then works for every row, including
all smaller sizes. The index set can be empty.
-/

noncomputable section
open Polynomial Filter
open scoped Classical Topology
namespace D7.Moments
open Ratio Pole Low

variable {I : Type} (S : Finset I) (p : I → Row) (q : Row)

structure Family : Prop where
  valid : positive q
  size : 3≤q.card
  rows : ∀ i ∈ S, positive (p i)
  lengths : ∀ i ∈ S, 2≤(p i).card ∧ (p i).card≤q.card
  different : ∀ i ∈ S, p i≠q

structure Good (t : ℚ) : Prop where
  pos : 0<t
  nonzero : eval (-t) (poly q) ≠ 0
  first : 0 < -L (poly q) (-t)
  next : 0 < second (poly q) (-t)
  regular : ∀ i ∈ S, D7.Moments.regular (p i) q (-t)
  sign : ∀ i ∈ S, Tall (p i) q → 0<ratio (p i) q (-t)

variable {S p q} (H : Family S p q)
include H

theorem good : ∀ᶠ t in atTop, Good S p q t := by
  have d : 0 < (poly q).natDegree := by rw [Ratio.degree]; have := H.size; omega
  have all : ∀ᶠ t in atTop, ∀ i ∈ S, D7.Moments.regular (p i) q (-t) ∧
      (Tall (p i) q → 0 < ratio (p i) q (-t)) := by
    apply (eventually_all_finset S).mpr
    intro i hi
    have hr := eventually_regular (H.different i hi)
    by_cases he : Tall (p i) q
    · have hpos := ratio_positive (H.different i hi) he (by rwa [Ratio.degree] at d)
      exact (hr.and hpos).mono (fun _ h => ⟨h.1,fun _ => h.2⟩)
    · simpa only [he,false_implies,and_true] using hr
  filter_upwards [eventually_gt_atTop (0:ℚ),Ratio.regular (monic q).ne_zero,
      first_positive (monic q).ne_zero d,second_positive (monic q).ne_zero d,all]
    with t ht a b c e
  exact ⟨ht,a,b,c,fun i hi => (e i hi).1,fun i hi => (e i hi).2⟩

variable {m n : ℕ} (l : ℕ)

def exceptionFree (S : Finset I) (p : I → Row) (q : Row) (m n l : ℕ) (t : ℚ) : Prop :=
  (∀ i ∈ S, Tall (p i) q) →
    1-t^n+t^m*((l:ℚ)+t)*∑ i ∈ S, ratio (p i) q (-t) ≠ 0

lemma choose_first (hm : 0<m) (hn : 0<n) :
    ∃ t, Good S p q t ∧ exceptionFree S p q m n l t := by
  by_cases ht : ∀ i ∈ S, Tall (p i) q
  · have E := avoid S p q l H.rows H.valid (by have := H.size; omega) H.different ht hm hn
    obtain ⟨t,ne,g⟩ := (E.and_eventually (good H)).exists
    exact ⟨t,g,fun _ => ne⟩
  obtain ⟨t,g⟩ := (good H).exists
  exact ⟨t,g,fun e => False.elim (ht e)⟩

variable {t : ℚ} (G : Good S p q t)
include G

lemma tall_limit {i : I} (hi : i ∈ S) (he : Tall (p i) q) :
    (∀ᶠ e in 𝓝[>] (0:ℚ), U (p i) (-t) (point q (-t) e) ≠ 0) ∧
      Tendsto (quotient (p i) q (-t)) (𝓝[>] 0) (𝓝 (ratio (p i) q (-t))) := by
  rcases he with h | h
  · exact one_short H.size (G.regular i hi) h
  · exact same_size H.size (G.regular i hi) h

lemma small_limit {i : I} (hi : i ∈ S) (he : ¬Tall (p i) q) :
    (∀ᶠ e in 𝓝[>] (0:ℚ), U (p i) (-t) (point q (-t) e) ≠ 0) ∧
      Tendsto (fun e => e*quotient (p i) q (-t) e) (𝓝[>] 0) (𝓝 1) := by
  apply tiny (H.lengths i hi).1 (G.regular i hi)
  have := (H.lengths i hi).2
  unfold Tall at he
  omega

lemma all_positive : ∀ᶠ e in 𝓝[>] (0:ℚ), ∀ i ∈ S,
    U (p i) (-t) (point q (-t) e) ≠ 0 ∧ 0 < quotient (p i) q (-t) e := by
  apply (eventually_all_finset S).mpr
  intro i hi
  by_cases he : Tall (p i) q
  · obtain ⟨h,lim⟩ := tall_limit H G hi he
    exact h.and (lim.eventually_const_lt (G.sign i hi he))
  obtain ⟨h,lim⟩ := small_limit H G hi he
  have pos : ∀ᶠ e in 𝓝[>] (0:ℚ), 0<e := self_mem_nhdsWithin
  filter_upwards [h,lim.eventually_const_lt zero_lt_one,pos] with e hn hp he'
  exact ⟨hn,pos_of_mul_pos_right hp he'.le⟩

lemma exceptional_ne (hex : exceptionFree S p q m n l t) :
    ∀ᶠ e in 𝓝[>] (0:ℚ),
      1-t^n+t^m*((l:ℚ)+t)*∑ i ∈ S, quotient (p i) q (-t) e ≠ 0 := by
  by_cases ht : ∀ i ∈ S, Tall (p i) q
  · have lim := tendsto_finsetSum S (fun i hi => (tall_limit H G hi (ht i hi)).2)
    exact ((lim.const_mul (t^m*((l:ℚ)+t))).const_add (1-t^n)).eventually_ne (hex ht)
  let c (i : I) : ℚ := if Tall (p i) q then 0 else 1
  have hs : 0 < ∑ i ∈ S, c i := by
    push Not at ht
    obtain ⟨i,hi,h⟩ := ht
    exact Finset.sum_pos' (fun j _ => by unfold c; split <;> simp)
      ⟨i,hi,by simp [c,h]⟩
  have id0 : Tendsto (fun e : ℚ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have piece (i) (hi : i ∈ S) :
      Tendsto (fun e => e*quotient (p i) q (-t) e) (𝓝[>] 0) (𝓝 (c i)) := by
    by_cases h : Tall (p i) q
    · simpa only [c,ite_eq_left h,zero_mul] using (id0.mul (tall_limit H G hi h).2)
    simp only [c,ite_eq_right h]
    exact (small_limit H G hi h).2
  have lim := (id0.mul_const (1-t^n)).add
    ((tendsto_finsetSum S piece).const_mul (t^m*((l:ℚ)+t)))
  rw [zero_mul,zero_add] at lim
  have gp := G.pos
  have hh : 0<t^m*((l:ℚ)+t)*∑ i ∈ S, c i := by positivity
  filter_upwards [lim.eventually_ne hh.ne'] with e he
  intro hz
  apply he
  rw [←Finset.mul_sum]
  linear_combination e*hz

lemma moment_sign : ∀ᶠ e in 𝓝[>] (0:ℚ), ∀ k, 0 < point q (-t) e k := by
  have pos : ∀ᶠ e in 𝓝[>] (0:ℚ), 0<e := self_mem_nhdsWithin
  filter_upwards [(first_limit q (-t) H.size).eventually_const_lt G.first,
    (second_limit q (-t) H.size G.nonzero).eventually_const_lt G.next,pos]
    with e a b h
  intro k
  unfold point coords
  split
  · exact a
  split
  · exact b
  exact pow_pos h _

omit G in
theorem simultaneous (hm : 0<m) (hn : 0<n) :
    ∃ (t : ℚ) (M : ℕ → ℚ), 0<t ∧ eval (-t) (poly q) ≠ 0 ∧
      U q (-t) M=0 ∧ V q (-t) M=0 ∧ (∀ k, 0<M k) ∧
      (∀ i ∈ S, U (p i) (-t) M ≠ 0 ∧ 0 < R (p i) (-t) M) ∧
      1-t^n+t^m*((l:ℚ)+t)*∑ i ∈ S, R (p i) (-t) M ≠ 0 := by
  obtain ⟨t,g,hex⟩ := choose_first H l hm hn
  obtain ⟨e,hp,hs,he⟩ := ((moment_sign H g).and
    ((all_positive H g).and (exceptional_ne H l g hex))).exists
  obtain ⟨hu,hv⟩ := intersection q (-t) H.size g.nonzero e
  exact ⟨t,point q (-t) e,g.pos,g.nonzero,hu,hv,hp,hs,he⟩

end D7.Moments
