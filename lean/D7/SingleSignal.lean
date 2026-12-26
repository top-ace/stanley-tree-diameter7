import D7.SingleBinary

/-! # Equality of the marked quadratic expression -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] {f g : Polynomial K} {b d l q m n : K}

lemma propagate (p : Polynomial K) (h : TwoTerms f b l (q+d*m))
    (k : TwoTerms g b l (q+d*n)) :
    2*((p*f).coeff 2-(p*g).coeff 2) = p.coeff 0*b*d*(m-n) := by
  rw [two_product_coeff,two_product_coeff,h.base,h.slope,k.base,k.slope]
  linear_combination p.coeff 0 * (h.twice-k.twice)

variable {s t u v : Trunk.Side} {j : Tag} (y z r : K)

lemma Linked.difference (e : Linked s t u v j) (h : regularEdge y z) (p : Polynomial K) :
    2*((p*conditioned y z r s t j).coeff 2-(p*conditioned y z r u v j).coeff 2) =
    p.coeff 0*startMass z (direct s)*coefficientMass y z s t j*(y-z)^2*
      (signal y z s t j-signal y z u v j) := by
  have a := e.coefficients y z r h
  have b := e.swap.coefficients y z r h
  rw [←e.mass_eq y z,←e.slope_eq y z r,←e.common_eq y z r] at b
  rw [conditioned,conditioned,←e.tips,←mul_assoc,←mul_assoc,propagate _ a b,zero_product_coeff,
    (row_moment r z (valid_tips y z h) (fun _ => State.direct_pos s)).base]

lemma terminal_mass_ne (h : regularEdge y z) (s : Trunk.Side) :
    startMass z (direct s)≠0 := by
  apply Multiset.prod_ne_zero
  intro hm
  obtain ⟨i,hi,f⟩ := Multiset.mem_map.mp hm
  exact valid_tips y z h i (State.direct_pos _ hi) (sub_eq_zero.mp f).symm

theorem Linked.signal_eq (e : Linked s t u v j) (h : regularEdge y z)
    (hy : y≠0) (hd : y≠z) : signal y z s t j=signal y z u v j := by
  have db := e.binary y z hy
  rw [binaryTotal,binaryTotal,←e.dark_type e.toOne] at db
  have k := congrArg (fun f : Polynomial K => f.coeff 2) db
  simp only [coeff_add] at k
  have a := e.difference y z y h 1
  rw [one_mul,one_mul,show (1:Polynomial K).coeff 0=1 by simp,one_mul] at a
  have b := e.difference y z z h (line y*C (edgeWeight y z (centreType s)))
  rw [zero_product_coeff,(minus_line y).base,show (C (edgeWeight y z (centreType s))).coeff 0=edgeWeight y z (centreType s) by simp] at b
  have hw := edge_regular_centre y z h e.trees.left
  have ne := mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hw.symm)
    (terminal_mass_ne y z h s)) (e.mass_ne y z h)) (pow_ne_zero 2 (sub_ne_zero.mpr hd))
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ne
  rw [mul_zero]
  linear_combination 2*k-a-b

end D7.Single
