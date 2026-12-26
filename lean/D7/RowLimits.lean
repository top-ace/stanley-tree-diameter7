import D7.FreeMoments

/-!
# The three limits on the intersection

The parameter e tends to zero through positive rational numbers.
For rows of size at most P - 2 we rescale the quotient by e.
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace D7.Moments
open Ratio Pole Low

variable {p q : Row} {s : ℚ}

def regular (p q : Row) (s : ℚ) : Prop :=
  eval s (poly p)≠0 ∧ eval s (poly q)≠0 ∧
    (p.card=q.card → eval s (W (poly p) (poly q)) ≠ 0)

lemma eventually_regular (hne : p≠q) :
    ∀ᶠ t : ℚ in atTop, regular p q (-t) := by
  filter_upwards [Ratio.regular (monic p).ne_zero,Ratio.regular (monic q).ne_zero,
    Ratio.regular (wronskian_ne (monic p) (monic q) (distinct.ne hne))] with t a b c
  exact ⟨a,b,fun _ => c⟩

def quotient (p q : Row) (s e : ℚ) := R p s (point q s e)

lemma same_size (hq : 3≤q.card) (h : regular p q s) (he : p.card=q.card) :
    (∀ᶠ e in 𝓝[>] (0:ℚ), U p s (point q s e) ≠ 0) ∧
      Tendsto (quotient p q s) (𝓝[>] 0) (𝓝 (ratio p q s)) := by
  have hp : 3≤p.card := by omega
  have hu : Tendsto (fun e => U p s (point q s e)) (𝓝[>] 0)
      (𝓝 (B p s 0 * -L (poly q) s + B p s 1)) := by
    simp only [point,←he,high_U p s hp]
    exact ((first_limit q s hq).const_mul _).add (tail_limit p s 1 (by omega))
  have hv : Tendsto (fun e => V p s (point q s e)) (𝓝[>] 0)
      (𝓝 (B p s 0*second (poly q) s + B p s 1 * -L (poly q) s + B p s 2)) := by
    simp only [point,←he,high_V p s hp]
    exact (((second_limit q s hq h.2.1).const_mul _).add
      ((first_limit q s hq).const_mul _)).add (tail_limit p s 2 (by omega))
  have hp0 := h.1
  have hq0 := h.2.1
  have ht := h.2.2 he
  have hn := distinct_lower hp0 hq0 ht
  have eu : B p s 0 * -L (poly q) s + B p s 1 =
      eval s (poly p)*(L (poly p) s-L (poly q) s) := by
    rw [zero,one,L,L]
    field_simp
    ring
  rw [eu] at hu
  have ev : B p s 0*second (poly q) s + B p s 1 * -L (poly q) s + B p s 2 =
      eval s (poly p) * (half (poly p) s - half (poly q) s -
        L (poly q) s * (L (poly p) s-L (poly q) s)) := by
    rw [zero,one,two,second]
    unfold L half
    field_simp
    ring
  rw [ev] at hv
  have hs := mul_ne_zero hp0 hn
  refine ⟨hu.eventually_ne hs,?_⟩
  have lim := hv.div hu hs
  rw [mul_div_mul_left _ _ hp0,sub_div,mul_div_cancel_right₀ _ hn,large_eq hp0 hq0 ht] at lim
  rw [ratio,ite_eq_left he]
  exact lim

lemma one_short (hq : 3≤q.card) (h : regular p q s) (he : p.card+1=q.card) :
    (∀ᶠ e in 𝓝[>] (0:ℚ), U p s (point q s e) ≠ 0) ∧
      Tendsto (quotient p q s) (𝓝[>] 0) (𝓝 (ratio p q s)) := by
  have hp : 2≤p.card := by omega
  have hu : Tendsto (fun e => U p s (point q s e)) (𝓝[>] 0) (𝓝 (B p s 0)) := by
    simp only [point,lower_U p s (show p.card<q.card by omega),
      show q.card-1-p.card = 0 by omega,pow_zero,one_mul]
    exact tail_limit p s 0 (by omega)
  have hv : Tendsto (fun e => V p s (point q s e)) (𝓝[>] 0)
      (𝓝 (B p s 0 * -L (poly q) s + B p s 1)) := by
    simp only [point,←he,next_V p s hp]
    exact ((first_limit q s hq).const_mul _).add (tail_limit p s 1 (by omega))
  have hp0 := h.1
  rw [zero] at hu
  rw [zero,one] at hv
  have lim := hv.div hu hp0
  rw [add_div,mul_div_cancel_left₀ _ hp0,add_comm] at lim
  rw [ratio,ite_eq_right (by omega),short,sub_eq_add_neg]
  exact ⟨hu.eventually_ne hp0,lim⟩

lemma tiny (hp : 2≤p.card) (h : regular p q s) (he : p.card+1<q.card) :
    (∀ᶠ e in 𝓝[>] (0:ℚ), U p s (point q s e) ≠ 0) ∧
      Tendsto (fun e => e*quotient p q s e) (𝓝[>] 0) (𝓝 1) := by
  have a := tail_limit p s 0 (count:=p.card-1) (by omega)
  have b := tail_limit p s 0 (count:=p.card) (by omega)
  have hn : B p s 0 ≠ 0 := by rw [zero]; exact h.1
  have hpos : ∀ᶠ e in 𝓝[>] (0:ℚ), 0 < e := self_mem_nhdsWithin
  constructor
  · filter_upwards [hpos,a.eventually_ne hn] with e he' ht
    rw [point,lower_U p s (by omega)]
    exact mul_ne_zero (pow_ne_zero _ he'.ne') ht
  have lim := b.div a hn
  rw [div_self hn] at lim
  apply lim.congr'
  filter_upwards [hpos] with e he'
  rw [Pi.div_apply,quotient,R,point,lower_V p s he,lower_U p s (by omega),
    show q.card-1-p.card=q.card-2-p.card+1 by omega,pow_succ]
  rw [←mul_div_assoc,mul_left_comm,←mul_assoc]
  exact (mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ he'.ne') he'.ne')).symm

end D7.Moments
