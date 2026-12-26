import D7.RowRecStarInfinity

/-!
# Scaling the off and on products at infinity

There are at most d spokes at a centre of degree d. After the common
scaling the product with the centre unselected has an extra zero,
whereas the selected product is a unit.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree)
open D7.Zero (RatY varY constY offWeight plain chosen phi psi varY_ne offFactor onFactor
  rowWeight labelSum)

variable {K : Type} [Field K] {z : K}

lemma cap_off_weight (hz : z≠1) (M : Multiset ℕ) :
    AtValue 0 (varY K^(M.sum+M.card)*offWeight (varY K)⁻¹ (capTilt z) M) ((z-1)⁻¹^M.card) := by
  induction M using Multiset.induction_on with
  | empty => simpa [offWeight] using at_one (0:K)
  | cons p M ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,show p+M.sum+(M.card+1)=p+1+(M.sum+M.card) by omega,
      pow_add,pow_succ' ((z-1)⁻¹),offWeight,Multiset.map_cons,Multiset.prod_cons,mul_mul_mul_comm]
    exact (cap_off_at hz p).mul ih

lemma cap_on_weight (K : Type) [Field K] {M : Multiset ℕ} (pos : D7.Zero.Positive M) :
    AtValue 0 (varY K^M.sum*(M.map (onFactor (varY K)⁻¹)).prod) ((-1)^M.card) := by
  induction M using Multiset.induction_on with
  | empty => simpa using at_one (0:K)
  | cons p M ih =>
    rw [Multiset.sum_cons,Multiset.card_cons,pow_add,pow_succ' (-1:K),
      Multiset.map_cons,Multiset.prod_cons,mul_mul_mul_comm]
    exact (cap_on_at K (pos p (Multiset.mem_cons_self ..))).mul
      (ih (fun i hi => pos i (Multiset.mem_cons_of_mem hi)))

def starScale (K : Type) [Field K] (s : Trunk.Side) :=
  varY K^((widths s).sum+(degree s+1))

lemma cap_unselected (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starScale K s*plain (varY K)⁻¹ (capTilt z) s) 0 := by
  have q : (widths s).sum+(degree s+1) =
      (D7.Zero.posStars s).card+1+((widths s).sum+(widths s).card) := by
    rw [D7.Zero.active_count];omega
  rw [starScale,q,pow_add,mul_assoc]
  simpa [plain] using ((at_var 0).pow ((D7.Zero.posStars s).card+1)).mul (cap_off_weight hz (widths s))

lemma cap_selected (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starScale K s*(capTilt z*chosen (varY K)⁻¹ s))
      ((z-1)⁻¹*(-1)^(widths s).card) := by
  have e := (cap_base hz).mul (cap_on_weight K (Trunk.widths_positive s))
  rw [starScale,chosen,D7.Zero.onWeight,pow_add,pow_succ,capTilt,inv_pow]
  have h := varY_ne K
  convert e using 1
  field_simp

def starRatio (z : K) (s : Trunk.Side) :=
  plain (varY K)⁻¹ (capTilt z) s / (capTilt z * chosen (varY K)⁻¹ s)

lemma cap_ratio (hz : z≠1) (s : Trunk.Side) : AtValue 0 (starRatio z s) 0 := by
  rw [starRatio,←mul_div_mul_left _ _ (show starScale K s≠0 from pow_ne_zero _ (varY_ne _))]
  simpa only [zero_div] using (cap_unselected hz s).div (cap_selected hz s)
    (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

lemma cap_den_ne (hz : z≠1) (s : Trunk.Side) : capTilt z*chosen (varY K)⁻¹ s≠0 :=
  right_ne_zero_of_mul ((cap_selected hz s).nonzero
    (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hz)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))))

lemma row_weight_one (z : K) (s : Trunk.Side) :
    rowWeight z (fun _ => 1) s = labelSum z (zeroRows s).sum := by
  unfold rowWeight
  induction zeroRows s using Multiset.induction_on with
  | empty => simp [labelSum]
  | cons c B ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,ih,D7.Zero.label_sum_add,one_mul]

def starRegular (z : K) (s : Trunk.Side) :=
  starRatio z s*rowWeight (constY z) (phi (varY K)⁻¹ (capTilt z)) s +
    rowWeight (constY z) (psi (varY K)⁻¹) s

lemma cap_regular_at (hz : z≠1) (s : Trunk.Side) :
    AtValue 0 (starRegular z s) (labelSum z (zeroRows s).sum) := by
  have h := at_literal 0 z
  have f := h.row_at (phi (varY K)⁻¹ (capTilt z)) (fun _ => 1) (fun p _ => cap_phi hz p) s
  have g := h.row_at (psi (varY K)⁻¹) (fun _ => 1) (fun _ hp => cap_psi K hp) s
  simpa only [zero_mul,zero_add,row_weight_one,starRegular] using ((cap_ratio hz s).mul f).add g

end D7.RowRec
