import D7.RowRecStarOneZero

/-!
# Taking the boundary value along x=y-1

The two endpoint types may have the same degree. The boundary
evaluation below works uniformly, since the mixed terms have already
been divided by yg.
-/

noncomputable section
namespace D7.RowRec
open Trunk (direct)
open State (effective terminalProd starProd)
open D7.Zero (formalZ formalY formalA labelZ LabelField varY_ne)

variable {s t u v : Trunk.Side}

lemma ray_x (r : LabelField) : AtValue r (formalY-1) (r-1) := (at_var _).sub (at_one _)

lemma ray_g : AtValue 0 (formalY*formalA) 0 := by
  have q := (at_var 0).mul (at_poly 0 (D7.Zero.tiltPoly formalZ))
  rw [zero_mul] at q
  exact q

lemma ray_identity :
    formalY*(1+(formalY-1))+formalY*formalA=labelZ*(1+(formalY-1)+formalY*formalA) := by
  have e : formalY+formalA=labelZ*(1+formalA) := D7.Zero.tilt_condition D7.Zero.formalZ_ne
  linear_combination formalY*e

lemma ray_fixed (s t : Trunk.Side) : fixedSet (formalY-1) formalY labelZ s t≠0 := by
  have w := (ray_x 1).terminal_at (at_literal _ formalZ) (outerTips s t)
  have k := (ray_x 0).roots_at (at_var _) (at_literal _ formalZ) (at_one _) t
  apply mul_ne_zero
  · exact w.nonzero (by simp [terminalProd,Multiset.map_const'])
  exact k.nonzero (by rw [zero_sub,roots_origin];exact one_ne_zero)

lemma ray_mixed (hs : effective s≠0) (ht : Trunk.children t≠0) :
    AtValue 0 (edgeMixed (formalY-1) formalY labelZ (formalY*formalA) s t)
      (isoTerminals formalZ t * (terminalProd (-1) formalZ (direct s)*
        starProd (-1) 0 formalZ (oneRow s))) := by
  have h := (ray_x 0).mixed_at (at_var _) (at_literal _ formalZ) ray_g s t
  rw [zero_sub,mixed_origin _ hs ht] at h
  exact h

theorem OneSpoke.origin (e : OneSpoke s t u v) (hs : effective s≠0) :
    terminalProd (-1) formalZ (direct s)*starProd (-1) 0 formalZ (oneRow s) =
      terminalProd (-1) formalZ (direct u)*starProd (-1) 0 formalZ (oneRow u) := by
  have k := e.mixed _ _ _ _ ray_identity (ray_fixed s t) (varY_ne _)
    (mul_ne_zero (varY_ne _) (D7.Zero.embedY_ne (D7.Zero.tilt_ne D7.Zero.formalZ_ne)))
  have a := ray_mixed hs e.trees.right
  rw [k] at a
  have w := a.unique (ray_mixed (e.effective_eq ▸ hs : effective u≠0) e.trees.right')
  have r : isoTerminals formalZ t=isoTerminals formalZ v := by rw [isoTerminals,isoTerminals,e.other]
  rw [←r] at w
  exact mul_left_cancel₀ (iso_ne t) w

end D7.RowRec
