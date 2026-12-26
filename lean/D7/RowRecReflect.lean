import D7.RowRecTopBalance

/-!
# Recovering the formal factors from the Laurent reading

The ratios w_(i+1)/w_i may be specialized to x_i-x_1 for i at least two
in the fraction field of the original coordinate ring. A common Taylor
translation on all rows then removes the normalization x_1=0.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

attribute [local instance] laurent_char

abbrev RatLabels := FractionRing Coords

def includeLabels : Coords →+* RatLabels := algebraMap Coords RatLabels

lemma include_inj : Function.Injective includeLabels :=
  IsFractionRing.injective Coords RatLabels

def labelUnit (i : ℕ) : RatLabelsˣ :=
  if h : 2 ≤ i then Units.mk0 (includeLabels (labels i)-includeLabels (labels 1))
    (sub_ne_zero.mpr (include_inj.ne (MvPolynomial.X_injective.ne (by omega))))
  else 1

def weightUnit (i : ℕ) : RatLabelsˣ := ∏ j∈Finset.range i, labelUnit j

def forgetOrder : Expo →+ (ℕ →₀ ℤ) where
  toFun := ofLex
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def unitPowers : ℕ → ℤ →+ Additive RatLabelsˣ :=
  fun i => zmultiplesHom _ (Additive.ofMul (weightUnit i))

def character : Multiplicative Expo →* RatLabels :=
  (Units.coeHom _).comp (AddMonoidHom.toMultiplicativeLeft
    ((Finsupp.liftAddHom unitPowers).comp forgetOrder))

def toLabels : Laurent →+* RatLabels :=
  (AddMonoidAlgebra.lift ℚ RatLabels Expo character).toRingHom

lemma toLabels_value (i : ℕ) : toLabels (mono (unitVec i))=weightUnit i := by
  change (AddMonoidAlgebra.lift ℚ RatLabels Expo character) (AddMonoidAlgebra.single (unitVec i) 1)=_
  rw [AddMonoidAlgebra.lift_single,Algebra.smul_def,map_one,one_mul]
  change (Additive.toMul ((Finsupp.liftAddHom unitPowers) (Finsupp.single i 1))).val=_
  rw [Finsupp.liftAddHom_apply_single,unitPowers,zmultiplesHom_apply,one_zsmul]
  rfl

lemma toLabels_ratio (i : ℕ) (hi : 0 < i) :
    toLabels (ratios laurentPoint i)=includeLabels (labels i)-includeLabels (labels 1) := by
  by_cases h : 2 ≤ i
  · apply mul_right_cancel₀ (weightUnit i).ne_zero
    rw [mon_ratio i h,←toLabels_value,←map_mul,mono_mul,stepVec,sub_add_cancel,
      toLabels_value,toLabels_value,weightUnit,Finset.prod_range_succ,Units.val_mul,
      labelUnit,mul_comm]
    simp only [h,↓reduceDIte]
    rfl
  · have h₁ : i=1 := by omega
    rw [ratios_low _ i (by omega),h₁,map_zero,sub_self]

lemma toLabels_full {W : Side} {p : ℕ} (sw : rowsOf p W) (vw : valid W) :
    (full (ratios laurentPoint) W).map toLabels=
      taylor (-(p*includeLabels (labels 1))) ((full labels W).map includeLabels) := by
  rw [specialize_full,specialize_full,←full_shift sw]
  apply congrArg product
  apply Multiset.map_congr rfl
  intro c hc
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  exact fun i hi => toLabels_ratio i (vw c hc i hi)

lemma taylor_div {K : Type} [CommRing K] {P Q : K[X]} {r : K}
    (h : (taylor r P).divX=(taylor r Q).divX) : P.divX=Q.divX := by
  obtain ⟨a,ha⟩ := (divX_iff _ _).mp h
  apply (divX_iff _ _).mpr
  refine ⟨a,taylor_injective r ?_⟩
  rw [map_sub,taylor_C,ha]

theorem readout_recovers {W U : Side} {p : ℕ} (sw : rowsOf p W) (su : rowsOf p U)
    (vw : valid W) (vu : valid U) (hp : 0<p) (eq : readout W=readout U) :
    G labels W=G labels U := by
  have h := congrArg (Polynomial.map toLabels) (divisor_div laurentPoint sw su hp eq)
  rw [specialize_div,specialize_div,toLabels_full sw vw,toLabels_full su vu] at h
  rw [G,G,(transform_injective _ _).eq_iff]
  apply Polynomial.map_injective includeLabels include_inj
  rw [specialize_div,specialize_div]
  exact taylor_div h

end D7.RowRec
