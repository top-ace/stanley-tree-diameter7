import D7.Reversed

/-!
# The two-size exclusion for all multiplicities

For multiplicities two and three we use the quadratic resultant.
Every larger multiplicity is handled by one symbolic identity.
-/

noncomputable section
open Polynomial
namespace D7.Reversed
variable {K : Type*} [Field K]

def resultant (a b c d e f : K) : K :=
  (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

lemma common_root {a b c d e f z : K} (h : a*z^2+b*z+c=0)
    (g : d*z^2+e*z+f=0) : resultant a b c d e f = 0 := by
  have hc : c = -(a*z^2+b*z) := by linear_combination h
  have hf : f = -(d*z^2+e*z) := by linear_combination g
  rw [hc,hf,resultant]
  ring

lemma first_coefficient (x y z : K) (l : ℕ) (hl : 2 ≤ l) :
    (rem x y z l).coeff 1 = y*z^2+(2*(l:K)-1)*(y-x)*z + (-x) := by
  rw [low _ _ _ (by omega : 1<l), read_bare x y z l 0]
  simp [coeff_zero_eq_eval_zero,line]
  ring

variable [CharZero K]

lemma exclude_two (x y z : K) (hx : x≠0) (hy : y≠0) (hxy : x≠y)
    (h : rem x y z 2 = 0) : False := by
  have a : y*z^2 + (3*(y-x))*z+(-x) = 0 := by
    have e := first_coefficient x y z 2 le_rfl
    rw [h,coeff_zero] at e
    push_cast at e
    linear_combination -e
  have b : (2*x*y+y^2)*z^2+(5*y^2-5*x^2)*z+(-2*x*y-x^2)=0 := by
    have e := congrArg (fun p : K[X] => p.coeff 2) h
    change (rem x y z 2).coeff 2 = _ at e
    rw [boundary _ _ _ (by decide : 0<2), read_bare x y z 2 1, middle_one] at e
    norm_num [Nat.choose] at e
    linear_combination e
  have res := common_root a b
  have val : 2*x*y*(x-y)^4 = 0 := by
    unfold resultant at res
    linear_combination res
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) val

lemma exclude_three (x y z : K) (hx : x≠0) (hy : y≠0) (hxy : x≠y)
    (h : rem x y z 3 = 0) : False := by
  have a : y*z^2+(5*(y-x))*z+(-x)=0 := by
    have e := first_coefficient x y z 3 (by decide)
    rw [h,coeff_zero] at e
    push_cast at e
    linear_combination -e
  have b : (3*x^2*y+9*x*y^2+2*y^3)*z^2+
      (15*x*y^2+19*y^3-15*x^2*y-19*x^3)*z+(-3*x*y^2-9*x^2*y-2*x^3)=0 := by
    have e := congrArg (fun p : K[X] => p.coeff 3) h
    change (rem x y z 3).coeff 3 = _ at e
    rw [boundary _ _ _ (by decide : 0<3),read_bare x y z 3 2,middle_two] at e
    norm_num [Nat.choose] at e
    linear_combination e
  have res := common_root a b
  have val : -36*x*y*(x-y)^6 = 0 := by
    unfold resultant at res
    linear_combination res
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) val

lemma exclude_large (x y z : K) (l : ℕ) (hl : 4≤l) (hxy : x≠y) (hz : z≠0)
    (h : rem x y z l = 0) : False := by
  have a := first_coefficient x y z l (by omega)
  have b := read_bare x y z l 2
  rw [← low x y z (show 2+1<l by omega), h, coeff_zero,middle_two,choose_three,
    Nat.cast_choose_two] at b
  rw [h,coeff_zero] at a
  push_cast at b
  have bad : (l:K)*(l-1)*(2*l-1)*z*(x-y)^3 = 0 := by
    linear_combination 6*b-6*((l:K)*((l:K)-1)/2*(x^2+y^2)+(l:K)^2*x*y)*a
  have h1 : (l:K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (l:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : l≠1))
  have h3 : 2*(l:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : 2*l≠1))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) hz)
    (pow_ne_zero _ (sub_ne_zero.mpr hxy)) bad

theorem exclude (x y z : K) (l : ℕ) (hl : 2 ≤ l) (hx : x≠0) (hy : y≠0)
    (hxy : x≠y) (hz : z≠0) : rem x y z l ≠ 0 := by
  intro h
  rcases (show l=2 ∨ l=3 ∨ 4≤l by omega) with rfl | rfl | h4
  · exact exclude_two x y z hx hy hxy h
  · exact exclude_three x y z hx hy hxy h
  · exact exclude_large x y z l h4 hxy hz h

end D7.Reversed
