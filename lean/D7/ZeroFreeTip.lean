import D7.ZeroFreeScale

/-!
# The terminal factor with arbitrary moments

A single terminal of label j contributes one factor of ε at an
ordinary parent. The divided factor at ε = 0 is sʲ(1+(s−j)x).
A special parent sees the constant sʲ instead.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [CommRing K] (s : K) (μ : ℕ → K)

def motion : Polynomial K := 1 + C s * X
def linearTip (j : ℕ) : Polynomial K := 1 + C (s-j)*X
def rowForm (c : Row) : Polynomial K := (c.map (linearTip s)).prod

lemma motion_mean (hm : unitMoments μ) : Hub.functional μ (motion s) = 1 := by
  have h : Hub.functional μ (X : Polynomial K) = 0 := by
    simpa [hm.2] using Hub.on_power μ 1
  have k : Hub.functional μ (1 : Polynomial K) = 1 := by
    simpa [hm.1] using Hub.on_power μ 0
  rw [motion,map_add,Hub.scalar,k,h,mul_zero,add_zero]

@[simp] lemma drop_motion : dropEx K (displacementX s) = motion s := by
  simp [displacementX,motion]

@[simp] lemma drop_centre : dropEx K (centreX s) = C s := by
  simp [centreX]

lemma divided_power (j : ℕ) : ∃ (q : Outer K) (d : K),
    centreX s ^ j = C (C (s^j)) + C X * q ∧
    dropEx K q = C d * motion s ∧ d*s = (j:K)*s^j := by
  induction j with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨q,d,e,h,k⟩ := ih
    refine ⟨C (C (s^n)) * displacementX s + q * centreX s, s^n+d*s,?_,?_,?_⟩
    · rw [pow_succ,e,pow_succ,map_mul,map_mul]
      unfold centreX
      ring
    · rw [map_add,map_mul,map_mul,dropEx_C,dropE_C,drop_motion,h,drop_centre,map_add,map_mul]
      ring
    rw [k,pow_succ,Nat.cast_succ]
    ring

lemma lift_constant (hm : unitMoments μ) (v : Polynomial K) : lifted μ (C v) = v := by
  have e : lifted μ 1 = 1 := by simpa [lifted,hm.1] using Hub.on_power (C ∘ μ) 0
  simpa only [e,mul_one] using Hub.scalar (lifted μ) v 1

lemma lift_power_start (hm : unitMoments μ) (j : ℕ) :
    dropE K (lifted μ (centreX s ^ j)) = s^j := by
  have k : Hub.functional μ (1 : Polynomial K) = 1 := by
    simpa [hm.1] using Hub.on_power μ 0
  rw [lifted_drop,map_pow,drop_centre,←map_pow]
  simpa only [k,mul_one] using Hub.scalar (Hub.functional μ) (s^j) 1

lemma tip_special (hm : unitMoments μ) {j : ℕ} (hj : j ≠ 0) :
    dropE K (special K (Hub.branch (freeFunctional s μ) (X^j))) = s^j := by
  rw [free_special_branch s μ hm,map_pow (substitute s),substitute_X,map_pow (special K),special_X,zero_pow hj,
    sub_zero,lift_power_start s μ hm]

lemma tip_ordinary (hm : unitMoments μ) {j : ℕ} (hj : j ≠ 0) :
    SeriesLead (substitute s (Hub.branch (freeFunctional s μ) (X^j))) 1
      (C (s^j)*linearTip s j) := by
  obtain ⟨q,d,e,h,k⟩ := divided_power s j
  refine ⟨C (lifted μ q) - q + displacementX s * centreX s ^ j,?_,?_⟩
  · rw [free_ordinary_branch s μ hm,map_pow,special_X,zero_pow hj,mul_zero,map_zero,
      zero_add,map_pow,substitute_X,pow_one]
    have f : lifted μ (centreX s ^ j) = C (s^j) + X * lifted μ q := by
      rw [e,map_add,lift_constant μ hm,Hub.scalar]
    rw [f,map_add,map_mul]
    linear_combination -e
  rw [map_add,map_sub,dropEx_C,lifted_drop,h,Hub.scalar,motion_mean s μ hm,mul_one,
    map_mul,drop_motion,map_pow,drop_centre]
  have r := congrArg (C : K →+* Polynomial K) k
  rw [map_mul,map_mul,map_pow] at r
  rw [linearTip,map_sub,motion,map_pow]
  linear_combination -X*r

lemma row_special (hm : unitMoments μ) (c : Row) (hc : Positive c) :
    dropE K (special K (c.map (fun j => Hub.branch (freeFunctional s μ) (X^j))).prod) =
      s^c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp
  | cons j c ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,tip_special s μ hm
      (hc j (Multiset.mem_cons_self _ _)).ne',ih (fun i hi => hc i (Multiset.mem_cons_of_mem hi)),
      Multiset.sum_cons,pow_add]

lemma row_ordinary (hm : unitMoments μ) (c : Row) (hc : Positive c) :
    SeriesLead (substitute s (c.map (fun j => Hub.branch (freeFunctional s μ) (X^j))).prod)
      c.card (C (s^c.sum)*rowForm s c) := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨1,by simp,by simp [rowForm]⟩
  | cons j c ih =>
    have a := tip_ordinary s μ hm (hc j (Multiset.mem_cons_self _ _)).ne'
    have b := ih (fun i hi => hc i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.map_cons,Multiset.prod_cons,map_mul,Multiset.card_cons,add_comm c.card,
      Multiset.sum_cons,pow_add,map_mul,rowForm,Multiset.map_cons,Multiset.prod_cons,←rowForm,
      mul_mul_mul_comm]
    exact a.mul b

end D7.Zero
