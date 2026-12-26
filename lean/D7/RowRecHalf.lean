import D7.RowRecPencil

/-!
# The degree of the pencil is forced

The coefficient at deg R + deg S in the Euler identity is a nonzero
multiple of deg(aR+bS-ab) - deg R. The bound on that identity forces
the pencil combination to be constant and hence 2 deg R=deg P.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma euler_top (P Q : Poly) :
    (P*euler Q).coeff (P.natDegree+Q.natDegree) =
      P.leadingCoeff * ((Q.natDegree:ℚ)*Q.leadingCoeff) := by
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (euler_bound Q),euler_coeff,
    coeff_natDegree,coeff_natDegree]

lemma euler_mixed (R S : Poly) (a b : ℚ) (hs : 0<S.natDegree) :
    (C a*euler R*(S+C b)).coeff (R.natDegree+S.natDegree) =
      a*((R.natDegree:ℚ)*R.leadingCoeff)*S.leadingCoeff := by
  rw [coeff_mul_add_eq_of_natDegree_le
    ((natDegree_C_mul_le _ _).trans (euler_bound R)) (natDegree_add_C).le,
    coeff_C_mul,euler_coeff,coeff_add,coeff_C,ite_eq_right hs.ne',add_zero,
    coeff_natDegree,coeff_natDegree]

variable {P R S : Poly} {a b c : ℚ}

lemma Pencil.high_coeff (e : Pencil P R S a b c) :
    (highPart a b P R S).coeff (R.natDegree+S.natDegree) =
      (((weightLine a b R S).natDegree:ℚ)-R.natDegree)*c*R.leadingCoeff*S.leadingCoeff := by
  have hp := congrArg leadingCoeff e.reduced
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C] at hp
  have hr := euler_mixed R S a b e.spos
  have hs := euler_mixed S R b a e.rpos
  rw [Nat.add_comm S.natDegree] at hs
  have hu := euler_top P (weightLine a b R S)
  rw [e.degree] at hu
  rw [highPart,coeff_add,coeff_add,hu,hr,hs,←e.equal_degree]
  linear_combination ((weightLine a b R S).natDegree:ℚ)*hp +
    (R.natDegree:ℚ)*R.leadingCoeff*S.leadingCoeff*e.sum

theorem Pencil.half (e : Pencil P R S a b c) : 2*R.natDegree=P.natDegree := by
  have d := e.degree
  have equal := e.equal_degree
  have lt := e.rl
  by_contra ne
  have hi := e.high_degree.trans_lt (show P.natDegree<R.natDegree+S.natDegree by omega)
  have h := e.high_coeff
  rw [coeff_eq_zero_of_natDegree_lt hi] at h
  have diff : ((weightLine a b R S).natDegree:ℚ)≠R.natDegree :=
    Nat.cast_injective.ne (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr diff) e.nc)
    (leadingCoeff_ne_zero.mpr e.r_ne)) (leadingCoeff_ne_zero.mpr e.s_ne) h.symm

end D7.RowRec
