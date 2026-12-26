import D7.ZeroBareObstruction

/-!
# Lifting the cleared columns into the field of the incidence identity

Here the roles of the two formal variables are exchanged: Z is the
outer indeterminate, so the polynomial degree used for the obstruction
is the degree in the original leaf-label variable.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def starEmbed : B →+* JointField := (embedY LabelField).comp (mapRingHom (embedY ℚ))

def starY := starEmbed (C X)
def starZ := starEmbed X
def starA := (starY-starZ)/(starZ-1)
def peelColumn := (1-starY)/(starZ-1)

lemma star_embed_inj : Function.Injective starEmbed :=
  (embedY_inj LabelField).comp (Polynomial.map_injective _ (embedY_inj ℚ))

lemma star_embed_ne {p : B} (h : p ≠ 0) : starEmbed p ≠ 0 := by
  rw [←_root_.map_zero starEmbed]
  exact star_embed_inj.ne h

lemma star_Y_nonzero : starY ≠ 0 := star_embed_ne (C_ne_zero.mpr X_ne_zero)

lemma star_Y_ne : starY ≠ 1 := by
  rw [starY,←_root_.map_one starEmbed]
  apply star_embed_inj.ne
  intro e
  have k := C_injective (e.trans (map_one (C : R →+* B)).symm)
  simpa using congrArg natDegree k

lemma star_Z_ne : starZ ≠ 1 := by
  rw [starZ,←_root_.map_one starEmbed]
  apply star_embed_inj.ne
  intro e
  simpa using congrArg natDegree e

lemma star_distinct : starY ≠ starZ := by
  apply star_embed_inj.ne
  intro e
  simpa using congrArg natDegree e

lemma star_a_ne : starA ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr star_distinct) (sub_ne_zero.mpr star_Z_ne)

lemma peel_column_ne : peelColumn ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr star_Y_ne.symm) (sub_ne_zero.mpr star_Z_ne)

lemma star_condition : starY+starA=starZ*(1+starA) := by
  have h := sub_ne_zero.mpr star_Z_ne
  unfold starA
  field_simp
  ring

lemma star_column_0 (p : ℕ) :
    onFactor starY p = peelColumn * starEmbed (reducedColumn 0 p) := by
  have k : (1-starY)*starEmbed (C (geometric p)) = 1-starY^p := by
    have e := congrArg (starEmbed.comp (C : R →+* B)) (geometric_identity p)
    simpa only [RingHom.comp_apply,_root_.map_mul,_root_.map_sub,_root_.map_one,
      _root_.map_pow,starY] using e
  rw [onFactor,←k,reducedColumn,zero_mul,add_zero,_root_.map_sub,_root_.map_mul,
    ←starZ,peelColumn]
  have h := sub_ne_zero.mpr star_Z_ne
  field_simp

lemma star_column_1 (p : ℕ) :
    offFactor starY starA p = peelColumn * starEmbed (reducedColumn 1 p) := by
  have e : reducedColumn 1 p = reducedColumn 0 p - C ((X:R)^p) := by
    simp [reducedColumn,sub_add_eq_sub_sub]
  have k : 1+starA = -peelColumn := by
    have hn := sub_ne_zero.mpr star_Z_ne
    unfold starA peelColumn
    field_simp
    ring
  rw [e,_root_.map_sub,mul_sub,←star_column_0,_root_.map_pow,_root_.map_pow,←starY,
    onFactor,offFactor]
  linear_combination starY^p*k

lemma star_regular : RegularShares starY starA := by
  intro p hp
  rw [star_column_1,star_column_0]
  have hn (w : R) : reducedColumn w p ≠ 0 := by
    rw [←leadingCoeff_ne_zero,(reduced_column_top w hp).2]
    exact geometric_ne hp
  exact ⟨mul_ne_zero peel_column_ne (star_embed_ne (hn 1)),
    mul_ne_zero peel_column_ne (star_embed_ne (hn 0))⟩

lemma star_products (M : Weights) :
    offWeight starY starA M = peelColumn^M.card * starEmbed (reducedProduct 1 M) ∧
      (M.map (onFactor starY)).prod = peelColumn^M.card * starEmbed (reducedProduct 0 M) := by
  induction M using Multiset.induction_on with
  | empty => simp [offWeight,reducedProduct]
  | cons p M ih =>
    rw [offWeight,Multiset.map_cons,Multiset.prod_cons,←offWeight,ih.1,
      Multiset.map_cons,Multiset.prod_cons,ih.2,star_column_1,star_column_0,reduced_cons,
      reduced_cons,_root_.map_mul,_root_.map_mul,Multiset.card_cons,pow_succ']
    constructor <;> ring

end D7.Zero
