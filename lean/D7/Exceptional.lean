import D7.PoleOrder

/-!
# The last exceptional sign

The two lists are the numerator and denominator labels after
cancellation of common factors. Poles force a pure denominator.
The equation at zero then contradicts integral positive labels.
-/

noncomputable section
open Polynomial
namespace D7.Pole
open D7.Low

def rootsOf : List ℕ → Poly
  | [] => 1
  | a :: l => (X-C (a:ℚ))*rootsOf l

lemma away (n : ℕ) (l : List ℕ) (h : n ∉ l) : eval (n:ℚ) (rootsOf l) ≠ 0 := by
  induction l with
  | nil => simp [rootsOf]
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [rootsOf,eval_mul,eval_sub,eval_C,eval_X]
    exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne h.1)) (ih h.2)

lemma extract (n : ℕ) (l : List ℕ) (h : n ∈ l) :
    ∃ m : ℕ, ∃ L : Poly, rootsOf l = (X-C (n:ℚ))^(m+1)*L ∧ eval (n:ℚ) L ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hl : n ∈ l
    · obtain ⟨m,L,e,hL⟩ := ih hl
      by_cases he : n=a
      · subst a
        exact ⟨m+1,L,by rw [rootsOf,e,pow_succ _ (m+1)]; ring,hL⟩
      · refine ⟨m,(X-C (a:ℚ))*L,by rw [rootsOf,e]; ring,?_⟩
        rw [eval_mul,eval_sub,eval_C,eval_X]
        exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne he)) hL
    · have e := (List.mem_cons.mp h).resolve_right hl
      subst a
      exact ⟨0,rootsOf l,by simp [rootsOf],away n l hl⟩

lemma repeat_poly (n l : ℕ) :
    rootsOf (List.replicate n l) = (X-C (l:ℚ))^n := by
  induction n with
  | zero => simp [rootsOf]
  | succ n ih => rw [List.replicate_succ,rootsOf,ih,pow_succ']

theorem pure_denominator (l : ℕ) (ps qs : List ℕ)
    (hpos : ∀ q ∈ qs, 0<q) (hd : ∀ q ∈ qs, q ∉ ps)
    (h : obstruction l (rootsOf ps) (rootsOf qs)) :
    ∀ u ∈ qs, u=l := by
  intro u hu
  obtain ⟨m,L,e,hL⟩ := extract u qs hu
  rw [e] at h
  have un : (u:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos u hu).ne'
  exact Nat.cast_injective (pole_order un (away u ps (hd u hu)) hL h).1

lemma double_impossible (x y : ℕ) (hx : 0<x) (hy : 0<y) (xn : x≠2) (yn : y≠2)
    (h : eval 0 (W (rootsOf [x,y]) ((X-C (2:ℚ))^2)) = 0) : False := by
  norm_num [rootsOf,W,derivative_mul,derivative_pow_succ,eval_mul] at h
  have he : x*y=x+y := by
    have z : (x:ℚ)*y=x+y := by linarith
    exact_mod_cast z
  have eq : (x-1)*(y-1)=1 := by
    have r : x-1+1=x := by omega
    have s : y-1+1=y := by omega
    nlinarith
  have := Nat.eq_one_of_mul_eq_one_right eq
  omega

lemma triple_impossible (x y z : ℕ) (hx : 1<x) (hy : 1<y) (hz : 1<z)
    (h : eval 0 (W (rootsOf [x,y,z]) ((X-C (1:ℚ))^3)) = 0) : False := by
  norm_num [rootsOf,W,derivative_mul,derivative_pow_succ,eval_mul] at h
  have he : 3*x*y*z=x*y+y*z+z*x := by
    have e : 3*(x:ℚ)*y*z=(x:ℚ)*y+y*z+z*x := by linarith
    exact_mod_cast e
  have A := Nat.mul_le_mul_right (y*z) hx
  have B := Nat.mul_le_mul_right (x*z) hy
  have C0 := Nat.mul_le_mul_right (x*y) hz
  nlinarith [show 0<x*y*z by positivity]

lemma orders (x y : ℕ) (h : x*y=2) : (x=1 ∧ y=2) ∨ (x=2 ∧ y=1) := by
  have hp : x ≠ 0 ∧ y ≠ 0 := mul_ne_zero_iff.mp (by omega)
  have le := Nat.le_mul_of_pos_right x (show 0<y by omega)
  rcases (show x=1 ∨ x=2 by omega) with rfl | rfl <;> omega

theorem impossible (l : ℕ) (ps qs : List ℕ)
    (hps : ∀ p ∈ ps, 0<p) (hqs : ∀ q ∈ qs, 0<q)
    (hd : ∀ q ∈ qs, q ∉ ps) (hlen : ps.length = qs.length) (hne : qs ≠ []) :
    ¬ obstruction l (rootsOf ps) (rootsOf qs) := by
  intro h
  have same := pure_denominator l ps qs hqs hd h
  obtain ⟨u,t,rfl⟩ := List.exists_cons_of_ne_nil hne
  have ul := same u (by simp)
  subst u
  have ln := hqs l (by simp)
  have lmem := hd l (by simp)
  have lnq : (l:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ln.ne'
  have e : rootsOf (l::t) = (X-C (l:ℚ))^(t.length+1)*1 := by
    rw [mul_one,←repeat_poly, show t.length+1 = (l::t).length from rfl, ←List.eq_replicate_of_mem same]
  rw [e] at h
  have hr := pole_order lnq (away l ps lmem) (by simp : eval (l:ℚ) (1:Poly) ≠ 0) h
  have hm : l*t.length=2 := by exact_mod_cast hr.2
  rw [mul_one] at h
  have h0 := origin h (by simp [lnq])
  rw [List.length_cons] at hlen
  rcases orders l t.length hm with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · rw [ht] at h0 hlen
    obtain ⟨x,y,z,rfl⟩ : ∃ x y z, ps=[x,y,z] := by
      match ps with
      | x::y::z::[] => exact ⟨_,_,_,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at hlen
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at lmem
    have hx := hps x (by simp)
    have hy := hps y (by simp)
    have hz := hps z (by simp)
    norm_num only [Nat.cast_one] at h0
    exact triple_impossible x y z (by omega) (by omega) (by omega) h0
  · rw [ht] at h0 hlen
    obtain ⟨x,y,rfl⟩ : ∃ x y, ps=[x,y] := by
      match ps with
      | x::y::[] => exact ⟨_,_,rfl⟩
      | [] | [_] | _::_::_::_ => simp at hlen
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at lmem
    have hx := hps x (by simp)
    have hy := hps y (by simp)
    norm_num only [Nat.cast_ofNat] at h0
    exact double_impossible x y hx hy (by omega) (by omega) h0

end D7.Pole
