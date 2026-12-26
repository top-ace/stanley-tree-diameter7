import D7.Ladder
import D7.WeightedForest

/-!
# Leading products from the two original trees

Use two polynomial variables. One carries the freely chosen star
coordinate u. The other records the scale and is set to zero only
after equal powers have been cancelled.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open Trunk

variable {R : Type} [CommRing R] (x : ℕ → R)

def dropScale : R[X][X] →+* R[X] := evalRingHom 0

lemma drop_C (a : R[X]) : dropScale (C a)=a := eval_C
lemma drop_X : dropScale (R:=R) X=0 := eval_X

lemma drop_y : dropScale ∘ (C ∘ ladder x) = ladder x := by
  funext i
  simp only [Function.comp_apply,drop_C]

lemma rising_arm (s : Side) :
    (arm X (C X) (C ∘ ladder x) s).map dropScale =
    C (unheaded (ladder x) s)*peak (C ∘ x) s := by
  have hr : Follows (dropScale (C X)) (dropScale ∘ (C ∘ ladder x)) (C ∘ x) := by
    rw [drop_C,drop_y]
    exact follow_ladder x
  rw [arm_at _ _ _ _ drop_X _ hr,drop_y]

def ordered (s t : Side) := combine X (C X) (C ∘ ladder x)
  (arm X (C X) (C ∘ ladder x) s) (arm X (C X) (C ∘ ladder x) t)

lemma leading (s t : Side) :
    dropScale (ordered x s t) = mass (ladder x) s * mass (ladder x) t *
      (first x s * first x t) := by
  rw [ordered,specialize_pair _ _ _ _ drop_X,rising_arm,rising_arm,drop_y,
      scalar,scalar,read_peak,read_peak,mass,mass]
  ring

variable [IsDomain R] {s t u w : Side}

lemma nonzero_ladder (i : ℕ) (_ : i≠0) : ladder x i ≠ 0 :=
  (RowRec.rising_monic x 1 (i-1)).ne_zero

theorem ordered_eq (m : Match s t u w) (hc : bareCount s t=bareCount u w) :
    ordered x s t=ordered x u w :=
  normalized (C ∘ ladder x) m hc X_ne_zero (C X)

theorem leading_product (m : Match s t u w) (hc : bareCount s t=bareCount u w) :
    first x s * first x t = first x u * first x w := by
  have e := congrArg dropScale (ordered_eq x m hc)
  rw [leading,leading,mass_invariant _ m] at e
  have k := mass_ne (ladder x) (nonzero_ladder x)
  exact mul_left_cancel₀ (mul_ne_zero (k u) (k w)) e

theorem bare_product (m : Match s t u w) (hs : leaves s=0) (ht : leaves t=0)
    (hu : leaves u=0) (hw : leaves w=0) :
    RowRec.G x (zeroRows s)*RowRec.G x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.G x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

theorem double_product (m : Match s t u w) (h : nu s t=2) :
    RowRec.G x (zeroRows s)*RowRec.G x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.G x (zeroRows w) := by
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  exact bare_product x m a b c d

theorem positive_product (m : Match s t u w) (hs : leaves s≠0) (ht : leaves t≠0)
    (hu : leaves u≠0) (hw : leaves w≠0) :
    RowRec.F (leaves s) x (zeroRows s)*RowRec.F (leaves t) x (zeroRows t) =
    RowRec.F (leaves u) x (zeroRows u)*RowRec.F (leaves w) x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,nullity,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

theorem mixed_product (m : Match s t u w) (hs : leaves s=0) (ht : leaves t≠0)
    (hu : leaves u=0) (hw : leaves w≠0) :
    RowRec.G x (zeroRows s)*RowRec.F (leaves t) x (zeroRows t) =
    RowRec.G x (zeroRows u)*RowRec.F (leaves w) x (zeroRows w) := by
  have hc : bareCount s t=bareCount u w := by simp [bareCount,nullity,hs,ht,hu,hw]
  simpa [first,hs,ht,hu,hw] using leading_product x m hc

end D7.Hub
