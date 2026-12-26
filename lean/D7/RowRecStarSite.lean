import D7.RowRecStarCharge

/-!
# Reading terminal labels at the pole of an isolate

The substitution z = y + (y-1)/(y^p-1) is unbounded on rational
arguments y>1 and hence still distinguishes all label multisets.
At that substitution the star component does not vanish.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (degree widths zeroRows)
open D7.Zero (formalZ LabelField labelSum embedY varY constY)

variable {p : ℕ} {s t u v : Trunk.Side}

def slotRoot {K : Type} [Field K] (y : K) (p : ℕ) := y+(y-1)/(y^p-1)

lemma slotRoot_gt (hp : 0<p) {y : ℚ} (hy : 1<y) : y<slotRoot y p :=
  lt_add_of_pos_right _ (div_pos (sub_pos.mpr hy) (sub_pos.mpr (one_lt_pow₀ hy hp.ne')))

lemma slotRoot_at (hp : 0<p) {y : ℚ} (hy : 1<y) :
    AtValue y (slotRoot formalZ p) (slotRoot y p) :=
  (at_var y).add (((at_var y).sub (at_one _)).div (((at_var y).pow p).sub (at_one _))
    (sub_ne_zero.mpr (one_lt_pow₀ hy hp.ne').ne'))

lemma slotRoot_ne (hp : 0<p) : slotRoot formalZ p≠1 := by
  intro h
  have e : 1<(2:ℚ) := by norm_num
  have a := slotRoot_at hp e
  rw [h] at a
  exact (e.trans (slotRoot_gt hp e)).ne' (a.unique (at_one _))

lemma slotRoot_tilt (hp : 0<p) :
    (formalZ-slotRoot formalZ p)/(slotRoot formalZ p-1)= -(formalZ^p)⁻¹ := by
  have e := div_mul_cancel₀ (formalZ-1) (sub_ne_zero.mpr (formal_powers p hp))
  rw [div_eq_iff (sub_ne_zero.mpr (slotRoot_ne hp))]
  have hz : formalZ≠0 := D7.Zero.varY_ne ℚ
  apply mul_right_cancel₀ (pow_ne_zero p hz)
  rw [mul_right_comm _ _ (formalZ^p),neg_mul,inv_mul_cancel₀ (pow_ne_zero _ hz)]
  unfold slotRoot
  linear_combination -e

lemma slotRoot_inj (hp : 0<p) : Function.Injective (labelSum (slotRoot formalZ p)) := by
  intro c d h
  apply curve_injective
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨y,hy⟩ := exists_gt (max 1 x)
  have u := (le_max_left _ _).trans_lt hy
  refine ⟨slotRoot y p,?_,((le_max_right _ _).trans_lt hy).trans (slotRoot_gt hp u)⟩
  have a (k : Row) : AtValue y (labelSum (slotRoot formalZ p) k) (labelSum (slotRoot y p) k) :=
    at_sum _ _ _ (fun _ _ => (slotRoot_at hp u).pow _)
  change eval _ _=eval _ _
  rw [curve_at,curve_at]
  exact (a c).unique (h.symm ▸ a d)

lemma star_eval (s : Trunk.Side) (a : LabelField) :
    eval₂ (embedY ℚ) a (D7.Zero.star (degree s) (widths s))=starWeight formalZ a s := by
  have q (M : D7.Zero.Weights) : eval₂ (embedY ℚ) a (D7.Zero.P M) =
      D7.Zero.offWeight formalZ a M := by
    induction M using Multiset.induction_on with
    | empty => simp [D7.Zero.offWeight]
    | cons p M ih =>
      rw [D7.Zero.P_cons,eval₂_mul,ih,D7.Zero.factor,eval₂_add,eval₂_one,eval₂_mul,eval₂_X,
        eval₂_C,map_pow,D7.Zero.offWeight,D7.Zero.offWeight,Multiset.map_cons,Multiset.prod_cons]
      rfl
  rw [D7.Zero.star,eval₂_add,q,eval₂_mul,eval₂_X,eval₂_C]
  simp [starWeight,D7.Zero.plain,D7.Zero.chosen,D7.Zero.onWeight,D7.Zero.head,D7.Zero.Q,
    map_multiset_prod,formalZ,varY]
  exact .inl (.inl rfl)

lemma StarData.star_root (e : StarData s t u v) (p : ℕ) :
    starWeight formalZ (-(formalZ^p)⁻¹) s≠0 := by
  rw [←star_eval]
  exact D7.Zero.star_nonvanishing _ (D7.Zero.embedY_inj _) (Trunk.centre_positive e.trees.left)
    (Trunk.widths_positive s) (by simpa [widths] using e.present) p

end D7.RowRec
