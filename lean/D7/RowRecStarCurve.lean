import D7.RowRecStarCompare

/-!
# The rational curve through z=1

Put w=1/a and z=1+w(y-1)/(1+w). On this curve each ordinary
child share is regular at w=0, equal to one. First differences of
label powers are computed using finite geometric sums.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY varY_ne labelSum phi chosen rowWeight)
open Trunk (widths zeroRows)

variable {K : Type} [Field K]

lemma at_product {I : Type} (s : Multiset I) (u : I → RatY K) (v : I → K)
    {r : K} (h : ∀ i∈s, AtValue r (u i) (v i)) : AtValue r (s.map u).prod (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_one r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma at_fin_sum {I : Type} (s : Finset I) (u : I → RatY K) (v : I → K)
    {r : K} (h : ∀ i∈s, AtValue r (u i) (v i)) :
    AtValue r (∑ i∈s,u i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using at_zero r
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

def geo (z : K) (n : ℕ) := ∑ i∈Finset.range n,z^i

lemma geo_identity (z : K) (n : ℕ) : (z-1)*geo z n=z^n-1 := mul_geom_sum _ _

lemma geo_difference (z : K) (n m : ℕ) : z^n-z^m=(z-1)*(geo z n-geo z m) := by
  rw [mul_sub,geo_identity,geo_identity]
  ring

lemma geo_at {z : RatY K} {r : K} (h : AtValue r z 1) (n : ℕ) :
    AtValue r (geo z n) (n:K) := by
  simpa [geo] using at_fin_sum (Finset.range n) (fun i => z^i) (fun i => (1:K)^i)
    (fun i _ => h.pow i)

def approach (y : K) := (constY y-1)/(1+varY K)
def approaching (y : K) := 1+varY K*approach y

lemma approach_at (y : K) : AtValue 0 (approach y) (y-1) := by
  simpa only [add_zero,div_one,approach] using
    ((at_literal 0 y).sub (at_one _)).div ((at_one _).add (at_var _)) (by simp)

lemma approaching_at (y : K) : AtValue 0 (approaching y) 1 := by
  simpa only [zero_mul,add_zero,approaching] using
    (at_one _).add ((at_var _).mul (approach_at y))

lemma approach_condition (y : K) :
    constY y+(varY K)⁻¹=approaching y*(1+(varY K)⁻¹) := by
  have a : 1+varY K≠0 := ((at_one 0).add (at_var 0)).nonzero (by simp)
  have b := varY_ne K
  unfold approaching approach
  field_simp
  ring

lemma share_at {y : K} (hy : y≠0) (p : ℕ) :
    D7.Zero.offFactor (constY y) (varY K)⁻¹ p≠0 ∧
    AtValue 0 (phi (constY y) (varY K)⁻¹ p) 1 := by
  have a := (at_literal 0 y).pow p
  have d := (at_var _).add a
  have b : 0+y^p≠0 := by rw [zero_add]; exact pow_ne_zero _ hy
  have k := d.nonzero b
  have t : varY K*D7.Zero.offFactor (constY y) (varY K)⁻¹ p=varY K+constY y^p := by
    rw [D7.Zero.offFactor,mul_add,mul_one,mul_inv_cancel_left₀ (varY_ne _)]
  refine ⟨right_ne_zero_of_mul (t.trans_ne k),?_⟩
  rw [phi,←mul_div_mul_left _ _ (varY_ne K),t,mul_inv_cancel_left₀ (varY_ne _)]
  simpa only [zero_add,div_self (pow_ne_zero _ hy)] using a.div d b

lemma approach_regular {y : K} (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    D7.Zero.RegularShares (constY y) (varY K)⁻¹ := by
  intro p hp
  refine ⟨(share_at hy p).1,?_⟩
  exact ((at_one 0).sub ((at_literal 0 y).pow p)).nonzero (sub_ne_zero.mpr (reg p hp).symm)

lemma row_powers (T : Row) (y : K) : (T.map (fun x => y^x)).prod=y^T.sum := by
  simpa only [Multiset.map_id'] using State.product_powers T y (fun i => i)

lemma low_at (y : K) (s : Trunk.Side) :
    AtValue 0 (lowPlate (constY y) (varY K) s) (y^(widths s).sum) := by
  have e := at_product (widths s) (fun p => varY K + constY y^p)
    (fun p => 0+y^p) (fun p _ => (at_var _).add ((at_literal _ _).pow p))
  simpa [lowPlate,row_powers] using e

lemma high_at (y : K) (s : Trunk.Side) :
    AtValue 0 (highPlate (constY y) (varY K) s) (y^(widths s).sum) := by
  have e := at_product (widths s) (fun p => varY K*constY y + constY y^p)
    (fun p => 0*y+y^p) (fun p _ => ((at_var _).mul (at_literal _ _)).add ((at_literal _ _).pow p))
  simpa [highPlate,row_powers] using e

lemma chosen_at_zero (y : K) (s : Trunk.Side) : AtValue 0 (chosen (constY y) s) (chosen y s) := by
  unfold chosen D7.Zero.onWeight D7.Zero.onFactor
  exact ((at_literal _ _).pow _).mul (at_product _ _ _ fun p _ =>
    (at_one _).sub ((at_literal _ _).pow p))

def leadingPick (y : K) (s : Trunk.Side) :=
  (0:K)^((zeroRows s).card-1)*chosen y s

lemma top_at_zero (y : K) (s : Trunk.Side) :
    AtValue 0 (topPlate (constY y) (varY K) s) (leadingPick y s) :=
  ((at_var _).pow _).mul (chosen_at_zero _ _)

end D7.RowRec
