import D7.SingleJet

/-! # Completing a comparison with known centre row -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {s t u v : Trunk.Side}

lemma third_at {y a : K} (z : K) (hy : y≠0) (r : RegularShares y a) (h : leaves s=0) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s 2).fst (chosen y s) := by
  have k := transit_at y z a hy h 2
  rw [on_side y z a r,TrivSqZeroExt.fst_mul,pin_fst,increment_fst,mul_one] at k
  exact k

lemma transit_zero (y z a : K) (s : Trunk.Side) (i : Fin 3) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst
      (Polynomial.eval 0 (statePoly y z a s i)) := by
  rw [transit_poly]
  exact at_poly _ _

lemma Placed.measured_zero (p : Placed s t u v) : measured s u=0 := by
  have hy : formalY≠0 := varY_ne _
  have h := joined_slant (p.transit_pair _ _ _ _ (trans_regular labelZ hy))
    (transit_core (varY JointField) _ _ _ p.trees formal_condition)
  rw [pin_fst,pin_fst,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    pin_fst,fst_eps,zero_mul,add_zero] at h
  apply (mul_eq_zero.mp h).resolve_left
  rw [preference,third_vanish _ _ _ _ p.lit',TrivSqZeroExt.fst_zero,mul_zero,mul_zero,
    sub_zero,sub_zero]
  have gg := ((at_one (0:JointField)).add (at_var 0)).mul (at_literal 0 formalA)
  have r : RegularShares formalY formalA := formal_shares formalZ
  have a := third_at labelZ hy r p.bare'
  have b := ordinary_at formalY labelZ formalA hy r v
  have c := transit_zero formalY labelZ formalA v 1
  apply (gg.mul (((at_literal 0 formalY).mul (a.mul b)).add ((at_var 0).mul (a.mul c)))).nonzero
  simp only [add_zero,one_mul,zero_mul]
  exact mul_ne_zero formalA_ne (mul_ne_zero hy (mul_ne_zero (chosen_ne u) (plain_ne v)))

theorem Placed.recover (p : Placed s t u v) : allChildren s t=allChildren u v := by
  have first := shifted_injective (side_table_valid s) (side_table_valid u)
    (side_cost_eq p.measured_zero)
  exact Seat.one_children p.trees ⟨p.bare.trans p.bare'.symm,p.dark⟩ ⟨p.leaves_eq,p.other⟩
    p.bare p.lit p.good ⟨by rw [Deck.bright_types,Deck.bright_types,p.first],first⟩

theorem Located.wide_recover (e : Located s t u v) (w : 2≤(children t).card) :
    allChildren s t=allChildren u v :=
  Placed.recover ⟨e,e.wide e.toOne w⟩

end D7.Single
