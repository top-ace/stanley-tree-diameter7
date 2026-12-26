import D7.ZeroBareSoloJet

/-!
# Cancellation through the quadratic coefficient at x = 0

The leading mass term carries a factor x². Its constant before that
factor is known at both trees. Since the reverse parameter has nonzero
constant, equality holds through degree two for the residual probes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma same_two_cancel {P U V : R} (hp : P.coeff 0 ≠ 0)
    (e : SameTwo (P*U) (P*V)) : SameTwo U V := by
  obtain ⟨a,b,c⟩ := e
  rw [zero_product_coeff,zero_product_coeff] at a
  have k := mul_left_cancel₀ hp a
  rw [one_product_coeff,one_product_coeff,k] at b
  have l := mul_left_cancel₀ hp (add_right_cancel b)
  rw [two_product_coeff,two_product_coeff,k,l] at c
  exact ⟨k,l,mul_left_cancel₀ hp (add_right_cancel c)⟩

lemma remove_quadratic {P Q A B U V : R} (hp : P.coeff 0 ≠ 0)
    (hb : A.coeff 0=B.coeff 0)
    (he : Q*(X^2*A) + P*U = Q*(X^2*B) + P*V) : SameTwo U V := by
  apply same_two_cancel hp
  have eq (i : ℕ) (hi : i≤2) : (P*U).coeff i = (P*V).coeff i := by
    have r := congrArg (fun p : R => p.coeff i) he
    rw [coeff_add,coeff_add,←mul_assoc,←mul_assoc,mul_comm Q,mul_assoc,mul_assoc,
      coeff_X_pow_mul',coeff_X_pow_mul'] at r
    have k : i-2=0 := by omega
    rw [k,zero_product_coeff,zero_product_coeff,hb] at r
    exact add_left_cancel r
  exact ⟨eq 0 (by decide),eq 1 (by decide),eq 2 le_rfl⟩

variable {s t u v : Trunk.Side} {j k : Tag}

lemma selected_empty (z a : ℚ) (ht : widths t=0) (hj : positive t={j}) :
    selectedMass 0 z a t=z^j.1 := by
  simp [selectedMass,hj,width_empty ht,terminalProd,Multiset.map_const']

lemma StarSolo.leading_equal (m : StarSolo s t u v j k) (z : ℚ) :
    (leadingSample z s t).coeff 0 = (leadingSample z u v).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,leading_sample,leading_sample,
    testMass,testMass,selected_empty _ _ m.short m.child,selected_empty _ _ m.short' m.child',
    clean_lit m.opp.1 _,clean_lit m.opp.2 _,m.roots_eq]
  simp [adjustment,m.none,m.none',m.direct_count,m.darks,effective]

theorem StarSolo.probe (m : StarSolo s t u v j k) {z : ℚ} (hz : z≠1) :
    SameTwo (singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1)
          (shortSwitch j.2.card) (emptySwitch t) j.2)
        (singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1)
          (shortSwitch j.2.card) (emptySwitch v) k.2) := by
  have h : (reversedParam z).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,parameter_sample,add_zero,mul_one]
    exact inv_ne_zero (sub_ne_zero.mpr hz)
  have e := remove_quadratic h (m.leading_equal z) (m.sample_identity hz)
  have f : emptySwitch s=emptySwitch u := by rw [emptySwitch,emptySwitch,m.direct_count]
  simpa only [soloProbe,m.darks,m.roots_eq,m.sizes,f] using e

end D7.Zero
