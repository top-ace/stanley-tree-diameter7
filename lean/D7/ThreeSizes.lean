import D7.Quadratic

/-!
# Three doubled sizes

A linear functional on three coefficients annihilates the off-diagonal
columns. Its value on the remaining column is nonzero by a sum of squares.
-/

noncomputable section
open Polynomial
namespace D7.Triples
open D7.Low

def row (y z : ℚ) := cubic (2*y*z*(y+z)) (y^2+4*y*z+z^2) (2*(y+z))

lemma row_identity (y z : ℚ) : X * row y z = lin y^2 * lin z^2 - C (y*z)^2 := by
  simp [row,lin,cubic,map_ofNat]
  ring

def pairs (x y z : ℚ) := x*y + y*z + z*x
def gap (x y z : ℚ) := (y-z)*(z-x)*(x-y)
def tail (s t r : ℚ) := s^2*t^2-2*s^3*r-6*s*t*r+36*r^2

lemma off_factor (x y z : ℚ) (B : Poly)
    (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2) :
    row y z * row x z - B * lin (2*z) =
      C z^2 * lin (2*x) * lin (2*y) * lin z^2 := by
  apply mul_left_cancel₀ (show (X : Poly) ≠ 0 from X_ne_zero)
  rw [mul_sub, ← mul_assoc X B, hb]
  simp [row,lin,cubic,map_ofNat]
  ring

def test (t r : ℚ) (f : Poly) : ℚ :=
  2*r*f.coeff 1 - t*f.coeff 0 - 12*r^2*f.coeff 4

lemma test_add (t r : ℚ) (f g : Poly) :
    test t r (f+g) = test t r f + test t r g := by
  simp only [test, coeff_add]
  ring

lemma test_mul (t r c : ℚ) (f : Poly) :
    test t r (C c * f) = c * test t r f := by
  simp only [test,coeff_C_mul]
  ring

lemma off_zero (x y z : ℚ) (B : Poly)
    (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2) :
    test (pairs x y z) (x*y*z) (row y z * row x z - B * lin (2*z)) = 0 := by
  rw [off_factor _ _ _ _ hb, ← map_pow, mul_assoc (C _), mul_assoc (C _), test_mul]
  have e : lin (2*x)*lin (2*y)*lin z^2 =
      quart (4*x*y*z*z) (2*pairs x y z*z+6*x*y*z) (z^2+4*pairs x y z) (2*(x+y+z)) := by
    simp [lin,quart,pairs,map_ofNat]
    ring
  rw [e]
  apply mul_eq_zero_of_right
  norm_num only [test,quart,coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C,coeff_X]
  simp [pairs]
  ring

lemma row_square (t r y z : ℚ) :
    let a := 2*y*z*(y+z)
    let b := y^2+4*y*z+z^2
    let c := 2*(y+z)
    test t r (row y z ^ 2) =
      2*r*(2*a*b)-t*a^2-12*r^2*(c^2+2*b) := by
  have general (a b c : ℚ) : test t r (cubic a b c ^ 2) =
      2*r*(2*a*b)-t*a^2-12*r^2*(c^2+2*b) := by
    have hs : cubic a b c ^ 2 = C (a^2) + X * (C (2*a*b) + X * (C (b^2+2*a*c)
        + X * (C (2*a+2*b*c) + X * (C (c^2+2*b) + X * (C (2*c) + X))))) := by
      simp [cubic,map_ofNat]
      ring
    rw [hs]
    norm_num only [test,coeff_add,coeff_X_mul,coeff_X_mul_zero,coeff_C]
    simp
  exact general _ _ _

def last (x y z : ℚ) : Poly :=
  C (y-z)*row y z^2 + C (z-x)*row x z^2 + C (x-y)*row x y^2

theorem diagonal (x y z : ℚ) :
    test (pairs x y z) (x*y*z) (last x y z) =
      4*gap x y z*tail (x+y+z) (pairs x y z) (x*y*z) := by
  simp only [last,test_add,test_mul,row_square,gap,tail,pairs]
  ring

theorem squares (x y z : ℚ) :
    let s := x+y+z
    let t := pairs x y z
    let r := x*y*z
    3*tail s t r =
      s^2 * ((x*y-y*z)^2+(y*z-z*x)^2+(z*x-x*y)^2) + (s*t-9*r)^2 + 27*r^2 := by
  dsimp only [tail,pairs]
  ring

lemma tail_pos {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    0 < tail (x+y+z) (pairs x y z) (x*y*z) := by
  have e := squares x y z
  dsimp only at e
  have h : 0 < 3 * tail (x+y+z) (pairs x y z) (x*y*z) := by
    rw [e]
    positivity
  linarith

theorem no_relation {x y z : ℚ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (B : Poly) (hb : X*B = lin x^2 * lin y^2 * lin z^2 - C (x*y*z)^2)
    (a b c d : ℚ) (hd : d ≠ 0)
    (h : C a * (row y z * row x z - B * lin (2*z)) +
         C b * (row y z * row x y - B * lin (2*y)) +
         C c * (row x z * row x y - B * lin (2*x)) + C d * last x y z = 0) : False := by
  have sy (m n : ℚ) : row m n = row n m := by
    simp [row,cubic,map_ofNat]
    ring
  have h1 := off_zero x y z B hb
  have h2 := off_zero x z y B (by rw [hb]; simp; ring)
  have h3 := off_zero y z x B (by rw [hb]; simp; ring)
  rw [show pairs x z y = pairs x y z by unfold pairs; ring,
      show x*z*y=x*y*z by ring, sy z y] at h2
  rw [show pairs y z x = pairs x y z by unfold pairs; ring,
      show y*z*x=x*y*z by ring, sy z x, sy y x] at h3
  have obs := congrArg (test (pairs x y z) (x*y*z)) h
  have h0 : test (pairs x y z) (x*y*z) 0 = 0 := by simp [test]
  simp only [test_add,test_mul,h1,h2,h3,mul_zero,zero_add,diagonal,h0] at obs
  have hg : gap x y z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hyz) (sub_ne_zero.mpr hzx)) (sub_ne_zero.mpr hxy)
  exact (mul_ne_zero hd (mul_ne_zero (mul_ne_zero (by norm_num) hg)
    (tail_pos hx hy hz).ne')) obs

end D7.Triples
