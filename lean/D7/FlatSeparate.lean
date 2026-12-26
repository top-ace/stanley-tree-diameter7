import D7.FlatSelect

/-! # Separating constant profiles of different lengths or radii -/
noncomputable section
open Polynomial Complex
namespace D7.Circle
open RowRec

variable {A B U V : Side} {m n p q : ℕ} {z : ℕ → ℚ} {ζ w : ℂ}

lemma hits_circle (n : ℕ) (hn : 0<n) (h : (w+(q:ℂ))^n=(q:ℂ)^n) :
    normSq (w+(q:ℝ)) = (q:ℝ)^2 := by
  have e := congrArg normSq h
  rw [_root_.map_pow, _root_.map_pow, normSq_natCast, ←pow_two] at e
  rw [ofReal_natCast]
  exact (pow_left_inj₀ (normSq_nonneg _) (sq_nonneg _) hn.ne').mp e

lemma different_base (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q)
    (hz : IsPrimitiveRoot ζ m) (hd : p≠q ∨ n<m) :
    (point p ζ+(q:ℂ))^n ≠ (q:ℂ)^n := by
  intro e
  have ee : point p ζ+(p:ℂ) = (p:ℂ)*ζ := by unfold point; ring
  have r : (point p ζ+(p:ℂ))^m=(p:ℂ)^m := by rw [ee,mul_pow,hz.pow_eq_one,mul_one]
  have s := Radii.ratio (by exact_mod_cast hp : 0<(p:ℝ)) (by exact_mod_cast hq : 0<(q:ℝ))
    (hits_circle m (by omega) r)
  rw [hits_circle n hn e,div_self (by positivity)] at s
  have h0 : point p ζ≠0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (sub_ne_zero.mpr (hz.ne_one hm))
  have he := (mul_eq_zero.mp (add_eq_left.mp s)).resolve_right (normSq_pos.mpr h0).ne'
  have hq' : (p:ℝ)-(q:ℝ)=0 :=
    (div_eq_zero_iff.mp he).resolve_right (by positivity)
  have t : p=q := by exact_mod_cast sub_eq_zero.mp hq'
  have lt := hd.resolve_left (not_ne_iff.mpr t)
  subst q
  rw [ee,mul_pow] at e
  exact hz.pow_ne_one_of_pos_of_lt hn.ne' lt
    (mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne')) (e.trans (mul_one _).symm))

lemma detect_zero (ha : Flat A m p) (hv : Flat V n q)
    (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q)
    (hz : IsPrimitiveRoot ζ m) (hd : p≠q ∨ n<m) :
    Detect z (point p ζ) A V := by
  refine ⟨0,fun _ h => by omega,?_⟩
  rw [jet_sub,_root_.map_sub,at_base ha hm hp hz,zero_sub,neg_ne_zero,
    Probe,trim_base,base_flat hv]
  intro e
  have h := eval_eq q n (point p ζ)
  rw [e,zero_mul] at h
  exact different_base hm hp hn hq hz hd (sub_eq_zero.mp h.symm)

theorem separate (ha : Flat A m p) (hu : Flat U m p) (hv : Flat V n q)
    (hm : 2≤m) (hp : 0<p) (hn : 0<n) (hq : 0<q) (hd : p≠q ∨ n<m)
    (eq : G labels A * G labels B = G labels U * G labels V) :
    G labels A=G labels U ∧ G labels B=G labels V := by
  have h : G labels A=G labels U := by
    by_contra ne
    obtain ⟨x,a,_⟩ := choose_line ne ne
    have hz := isPrimitiveRoot_exp m (show m≠0 by omega)
    exact exclusive ha hm hp hz eq (detection ha hu hm hp hz a) (detect_zero ha hv hm hp hn hq hz hd)
  rw [←h] at eq
  exact ⟨h,mul_left_cancel₀ (G_nonzero (by rw [flat_card ha]; omega)) eq⟩

end D7.Circle
