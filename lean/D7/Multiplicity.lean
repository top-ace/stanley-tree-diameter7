import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FieldSimp

/-!
# Reading a multiplicity after the transverse restriction

The variable X is the remaining transverse coordinate U_c after
V_c has been set to zero. Indices in s are copies of c. No regularity
of the ratios at these indices is assumed or used.
-/

noncomputable section
open scoped Classical
open Polynomial
namespace D7.Order

variable {K I : Type*} [Field K] (s t : Finset I) (U W : I → K[X]) (H : K[X])

def top : K[X] :=
  H * (∏ i ∈ s, U i) + ∑ i ∈ s, W i * ∏ k ∈ s.erase i, U k

def bracket : K :=
  eval 0 H + ∑ i ∈ s, eval 0 (W i) / eval 0 (U i)

theorem extract (hd : Disjoint s t) (hu : ∀ i ∈ s, U i = X)
    (hw : ∀ i ∈ s, W i = 0) :
    top (s∪t) U W H = X^s.card * top t U W H := by
  have hprod : ∏ i ∈ s, U i = X^s.card :=
    (Finset.prod_congr rfl hu).trans (Finset.prod_const _)
  rw [top,top,Finset.prod_union hd,hprod,Finset.sum_union hd,
    Finset.sum_eq_zero (s:=s) (fun i hi => by rw [hw i hi,zero_mul]),zero_add,
    mul_add,Finset.mul_sum,mul_left_comm H]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hn : i ∉ s := fun hm => Finset.disjoint_left.mp hd hm hi
  have he : (s∪t).erase i = s ∪ t.erase i := by
    ext k
    by_cases e : k=i <;> simp [e,hn]
  rw [he,Finset.prod_union (hd.mono_right (Finset.erase_subset _ _)),hprod,mul_left_comm]

theorem value (hu : ∀ i ∈ s, eval 0 (U i) ≠ 0) :
    eval 0 (top s U W H) = bracket s U W H * ∏ i ∈ s, eval 0 (U i) := by
  rw [top,bracket,eval_add,eval_mul,eval_prod,eval_finsetSum,add_mul,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul,eval_prod,←Finset.prod_erase_mul _ _ hi]
  have h := hu i hi
  field_simp

theorem exact_order (hd : Disjoint s t) (hs : ∀ i ∈ s, U i = X)
    (hw : ∀ i ∈ s, W i = 0) (hu : ∀ i ∈ t, eval 0 (U i) ≠ 0)
    (hb : bracket t U W H ≠ 0) :
    X^s.card ∣ top (s∪t) U W H ∧ ¬ X^(s.card+1) ∣ top (s∪t) U W H := by
  rw [extract s t U W H hd hs hw,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,value t U W H hu]
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr hu)

end D7.Order
