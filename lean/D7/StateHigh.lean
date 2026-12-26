import D7.StateFlip

/-!
# Highest-degree identity at two positive centres

Specialize at v = x. The y-scaled side products agree, first away
from the origin and hence identically as polynomials in 1/y.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma fixed_core (x y z g : ℚ) (h : bothLit s t) :
    scaledCore (n:=2) x x y z g s t =
      y * ((leftState x x y z g s + x * rightState x x y z g s) *
        (leftState x x y z g t + x * rightState x x y z g t)) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin]
  ring

lemma flipped_eq (m : Match s t u w) (h : bothLit s t)
    (x z a r : ℚ) (ha : (z-1)*a = 1+x) (hr : r ≠ 0) :
    flipped x z (a*(1-z*r)) r s * flipped x z (a*(1-z*r)) r t =
      flipped x z (a*(1-z*r)) r u * flipped x z (a*(1-z*r)) r w := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have e := m.core x x r⁻¹ z g he
  rw [fixed_core x _ _ _ h,fixed_core x _ _ _ ((recognize m).mp h)] at e
  have k := mul_left_cancel₀ (inv_ne_zero hr) e
  have f (b : Side) := side_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) b
  have hg : r*g=a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  rw [←hg,←f,←f,←f,←f,mul_mul_mul_comm,mul_mul_mul_comm (r^exponent u),
    ←pow_add,←pow_add,exponent_total m,k]

def flipPoly (x z a : ℚ) (s : Side) :=
  flipped (C x) (C z) (C a*(1-C z*X)) X s

lemma eval_flip (x z a r : ℚ) (s : Side) :
    eval r (flipPoly x z a s) = flipped x z (a*(1-z*r)) r s := by
  unfold flipPoly flipped flippedBase flippedDark flippedLit terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

theorem high_product (m : Match s t u w) (h : bothLit s t)
    (x z a : ℚ) (ha : (z-1)*a=1+x) :
    flipped x z a 0 s * flipped x z a 0 t = flipped x z a 0 u * flipped x z a 0 w := by
  have e : flipPoly x z a s * flipPoly x z a t = flipPoly x z a u * flipPoly x z a w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [eval_mul,eval_mul,eval_flip,eval_flip,eval_flip,eval_flip]
    exact flipped_eq m h _ _ _ _ ha hr.ne'
  simpa only [eval_mul,eval_flip,mul_zero,sub_zero,mul_one] using congrArg (eval 0) e

end D7.State

