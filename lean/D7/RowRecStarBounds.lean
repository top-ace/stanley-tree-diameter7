import D7.RowRecStarPole

/-!
# Two rational tests for the exceptional isolate

At y=2 the sign orders the widths. If the positive centre has
another neighbour then the star has degree one. The second test
at y=1/4 forces the isolate to have width one.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves)
open D7.Zero (posStars)

lemma large_test {P T Q A : ℚ} (hp : 1<P) (ht : 1<T) (hq : 2≤Q)
    (ha : 1<A) (eq : (T-P)*(2*Q-1)=A*(1-P)*(Q-1)) :
    T<P ∧ A<4 := by
  have d : 0<2*Q-1 := by linarith
  have g : 0<Q-1 := by linarith
  have f : 0<P-1 := by linarith
  have k : (P-T)*(2*Q-1)=A*(P-1)*(Q-1) := by linear_combination -eq
  have pos : 0<P-T := pos_of_mul_pos_left (k.trans_gt (by positivity)) d.le
  refine ⟨sub_pos.mp pos,?_⟩
  by_contra! high
  have a : 4*(P-1)*(Q-1)≤A*(P-1)*(Q-1) := by gcongr
  have b : (P-T)*(2*Q-1)<(P-1)*(2*Q-1) :=
    mul_lt_mul_of_pos_right (by linarith) d
  have c : 2*Q-1<4*(Q-1) := by linarith
  linarith [mul_lt_mul_of_pos_left c f]

lemma small_test {P T Q : ℚ} (hp : 0<P) (hp' : P≤1/4) (ht : 0<T)
    (hq : 0<Q) (hq' : Q≤1/4)
    (eq : (T-P)*(1/4*Q-1)=1/4*(1-P)*(Q-1)) : 1/16<T := by
  have a : 1/4*(3/4)*(3/4)≤1/4*(1-P)*(1-Q) := by
    have x : 3/4≤1-P := by linarith
    have y : 3/4≤1-Q := by linarith
    gcongr
  have b : (T-P)*(1-1/4*Q)≤T := by
    have c : 0<1-1/4*Q := by linarith
    nlinarith [mul_pos hp c,mul_pos ht hq]
  linarith

lemma high_pow {m : ℕ} (hm : 0<m) : (2:ℚ)≤2^m := by
  simpa using (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone
    (show 1≤m by omega)

lemma small_pow {m : ℕ} (hm : 0<m) : (1/4:ℚ)^m≤1/4 := by
  simpa using (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4)
    (by norm_num : (1/4:ℚ)<1)).antitone (show 1≤m by omega)

variable {s t u v : Trunk.Side}

lemma EdgePoint.small_cases (e : EdgePoint s t u v) (diff : leaves t≠leaves v) :
    ((posStars t).card=0 ∧ spoke t=spoke s) ∨
    (degree s=1 ∧ spoke t=1 ∧ 2≤spoke s ∧ 0<(posStars t).card) := by
  have a := e.test diff (by norm_num : (0:ℚ)<2) (by norm_num)
  have hs := spoke_positive e.edge
  have ht := spoke_positive e.single
  have hd : 0<degree s := Trunk.centre_positive e.trees.left
  rcases eq_zero_or_pos (posStars t).card with none|pos
  · left
    rw [none,pow_zero] at a
    refine ⟨none,(pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective ?_⟩
    linarith
  obtain ⟨lt,small⟩ := large_test (one_lt_pow₀ (by norm_num) hs.ne')
    (one_lt_pow₀ (by norm_num) ht.ne') (high_pow pos) (one_lt_pow₀ (by norm_num) hd.ne') a
  have d : degree s=1 := by
    by_contra ne
    have k := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone
      (show 2≤degree s by omega)
    linarith
  have h := e.test diff (by norm_num : (0:ℚ)<1/4) (by norm_num)
  rw [d,pow_one] at h
  have b := small_test (by positivity) (small_pow hs) (by positivity)
    (by positivity) (small_pow pos) h
  have t1 : spoke t=1 := by
    by_contra ne
    have k := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4)
      (by norm_num : (1/4:ℚ)<1)).antitone (show 2≤spoke t by omega)
    linarith
  have ts := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).lt_iff_lt.mp lt
  exact .inr ⟨d,t1,by omega,pos⟩

end D7.RowRec
