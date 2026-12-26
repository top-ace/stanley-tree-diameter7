import D7.RowRecStarMass

/-!
# The value and first difference along the curve

At zero the slot splits into finite geometric sums. The possible
correction in the degree test occurs only for a single spoke. The one
in the label test occurs only for two spokes.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (varY constY RatY varY_ne chosen posStars centreSum residualSum)

variable {K : Type} [Field K] (y : K) {s t u v : Trunk.Side}

def slotBase (y P C : K) (r : ℕ) := y*P*geo y r+C*geo y (r+1)

lemma slot_reduced (P C F : K) (r : ℕ) :
    slotValue y P C F F r=(1-y)*F*slotBase y P C r := by
  rw [slotValue,slotBase,geo,geo]
  have q := mul_neg_geom_sum y (r+1)
  rw [pow_succ] at q
  linear_combination -F*y*P*mul_neg_geom_sum y r-F*C*q

lemma slot_at (s t : Trunk.Side) :
    AtValue 0 (slotValue (constY y) (lowPlate (constY y) (varY K) s)
      (topPlate (constY y) (varY K) s) (lowPlate (constY y) (varY K) t)
      (highPlate (constY y) (varY K) t) (widths t).card)
    ((1-y)*y^(widths t).sum*slotBase y (y^(widths s).sum) (leadingPick y s) (widths t).card) := by
  rw [←slot_reduced]
  let h := at_literal 0 y
  let p := low_at y s
  let c := top_at_zero y s
  exact (((h.mul p).add c).mul (high_at y t)).sub
    (((h.mul (p.add c)).mul (low_at y t)).mul (h.pow _))

lemma path_head (t : Trunk.Side) :
    AtValue 0 (headEntry (constY y) (approaching y) t) (y^(posStars t).card) := by
  simpa only [one_pow,one_mul,headEntry] using
    ((approaching_at y).pow (leaves t)).mul ((at_literal _ y).pow (posStars t).card)

lemma constY_ne {y : K} (ne : y≠0) : constY y≠0 := (at_literal 0 y).nonzero ne

lemma label_path (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    (1-constY y)*lowPlate (constY y) (varY K) t*
      ((lowPlate (constY y) (varY K) s+topPlate (constY y) (varY K) s)*
        (varY K*approach y*geoChange y s t u v)+
      topPlate (constY y) (varY K) s*(residualSum (constY y) (approaching y) (varY K)⁻¹ s-
        residualSum (constY y) (approaching y) (varY K)⁻¹ u))+
    (headEntry (constY y) (approaching y) t-headEntry (constY y) (approaching y) v)*
      slotValue (constY y) (lowPlate (constY y) (varY K) s)
      (topPlate (constY y) (varY K) s) (lowPlate (constY y) (varY K) t)
      (highPlate (constY y) (varY K) t) (widths t).card=0 := by
  rw [←summed_change y e]
  exact star_comparison _ _ _ _ e (constY_ne hy) (approach_condition y) (approach_regular hy reg)
    (mul_inv_cancel₀ (varY_ne _))

lemma base_cancel {y : K} (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) (m : ℕ) :
    (1-y)*y^m≠0 := by
  have k := reg 1 (by decide)
  rw [pow_one] at k
  exact mul_ne_zero (sub_ne_zero.mpr k.symm) (pow_ne_zero _ hy)

theorem degree_test (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1) :
    leadingPick y s*(centreSum y 1 s-centreSum y 1 u)+
    (y^(posStars t).card-y^(posStars v).card)*
      slotBase y (y^(widths s).sum) (leadingPick y s) (widths t).card=0 := by
  have f := ((at_one _).sub (at_literal 0 y)).mul (low_at y t)
  have g := ((low_at y s).add (top_at_zero y s)).mul
    (((at_var _).mul (approach_at y)).mul (geoChange_at y hy s t u v))
  have k := (f.mul (g.add ((top_at_zero y s).mul (residual_at y hy reg e)))).add
    (((path_head y t).sub (path_head y v)).mul (slot_at y s t))
  rw [label_path y e hy reg] at k
  have h := k.unique (at_zero _)
  apply mul_left_cancel₀ (base_cancel hy reg (widths t).sum)
  linear_combination h

def secondPick (y : K) (s : Trunk.Side) :=
  (0:K)^((zeroRows s).card-2)*chosen y s

def nextPick (y : K) (s : Trunk.Side) :=
  (varY K)^((zeroRows s).card-2)*chosen (constY y) s

lemma next_at (s : Trunk.Side) : AtValue 0 (nextPick y s) (secondPick y s) :=
  ((at_var _).pow _).mul (chosen_at_zero _ _)

lemma let_head (eq : (posStars t).card=(posStars v).card) :
    headEntry (constY y) (approaching y) t-headEntry (constY y) (approaching y) v=
      varY K*(approach y*(geo (approaching y) (leaves t)-geo (approaching y) (leaves v))*
        constY y^(posStars t).card) := by
  rw [headEntry,headEntry,←eq,←sub_mul,geo_difference,
    show approaching y-1=varY K*approach y by unfold approaching;ring]
  ring

theorem label_test (e : StarData s t u v) (hy : y≠0) (reg : ∀ p : ℕ, 0<p → y^p≠1)
    (big : 2≤(zeroRows s).card) (eq : (posStars t).card=(posStars v).card) :
    (y-1)*y^(widths s).sum*(loadGap K s t u v +
      (leaves t-leaves v:K)*y^((posStars t).card+1)*geo y (widths t).card)+
    secondPick y s*(centreSum y 1 s-centreSum y 1 u)=0 := by
  have f := ((at_one _).sub (at_literal 0 y)).mul (low_at y t)
  have g := ((low_at y s).add (top_at_zero y s)).mul
    ((approach_at y).mul (geoChange_at y hy s t u v))
  have q := ((approach_at y).mul
    ((geo_at (approaching_at y) (leaves t)).sub (geo_at (approaching_at y) (leaves v)))).mul
      ((at_literal 0 y).pow (posStars t).card)
  have k := (f.mul (g.add ((next_at y s).mul (residual_at y hy reg e)))).add
    (q.mul (slot_at y s t))
  have h := label_path y e hy reg
  have he : topPlate (constY y) (varY K) s=varY K*nextPick y s := by
    rw [topPlate,nextPick,←mul_assoc,←pow_succ',show (zeroRows s).card-2+1=
      (zeroRows s).card-1 by omega]
  rw [let_head y eq] at h
  suffices g₀ : ∀ {Q : RatY K} {r : K}, AtValue 0 Q r → varY K*Q=0 → r=0 by
    have b := g₀ k (by rw [he] at h ⊢; linear_combination h)
    rw [show leadingPick y s=0 by
      rw [leadingPick,zero_pow (by omega : (zeroRows s).card-1≠0),zero_mul],slotBase] at b
    apply mul_left_cancel₀ (base_cancel hy reg (widths t).sum)
    rw [pow_succ]
    linear_combination b
  intro Q r he hz
  rw [(mul_eq_zero.mp hz).resolve_left (varY_ne _)] at he
  exact he.unique (at_zero _)

end D7.RowRec
