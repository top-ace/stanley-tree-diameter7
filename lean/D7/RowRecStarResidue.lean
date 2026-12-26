import D7.RowRecStarSite

/-!
# The residue of each family of rows

Only an isolate contributes a pole. The same width on a spoke
contributes no residue, since the unselected product then vanishes.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree widths zeroRows)
open D7.Zero (formalZ LabelField labelSum varY constY RatY plain chosen phi psi offFactor
  rowWeight bucket)

variable {K : Type} [Field K] {r z y a : K} {Z Y A : RatY K}

lemma AtValue.plain_at (hy : AtValue r Y y) (ha : AtValue r A a) (s : Trunk.Side) :
    AtValue r (plain Y A s) (plain y a s) :=
  at_product _ _ _ fun p _ => (at_one _).add (ha.mul (hy.pow p))

lemma AtValue.chosen_at (hy : AtValue r Y y) (s : Trunk.Side) :
    AtValue r (chosen Y s) (chosen y s) :=
  (hy.pow _).mul (at_product _ _ _ fun p _ => (at_one _).sub (hy.pow p))

lemma AtValue.types_at (hy : AtValue r Y y) (hz : AtValue r Z z) (m : Multiset Trunk.Kind) :
    AtValue r (D7.Zero.typeValue Y Z m) (D7.Zero.typeValue y z m) :=
  at_sum _ _ _ fun i _ => (hy.pow i.1).mul (hz.pow i.2)

lemma AtValue.row_at (hz : AtValue r Z z) (f : ℕ → RatY K) (g : ℕ → K)
    (h : ∀ p : ℕ, 0<p → AtValue r (f p) (g p)) (s : Trunk.Side) :
    AtValue r (rowWeight Z f s) (rowWeight z g s) :=
  at_sum _ _ _ fun _ hc => (h _ (D7.Zero.zero_row_positive hc)).mul
    (at_sum _ _ _ fun _ _ => hz.pow _)

lemma AtValue.load_at (hy : AtValue r Y y) (hz : AtValue r Z z)
    (h : ∀ p : ℕ, 0<p → y^p≠1) (s t : Trunk.Side) :
    AtValue r (starLoad Y Z s t) (starLoad y z s t) :=
  (hy.types_at hz _).add (hz.row_at _ _ (fun p hp => (hy.pow p).neg.div
    ((at_one _).sub (hy.pow p)) (sub_ne_zero.mpr (h p hp).symm)) s)

def poleRow (p k : ℕ) : K := if p=k then -1 else 0

lemma pole_row (p : ℕ) (s : Trunk.Side) (z : K) :
    rowWeight z (poleRow p) s= -labelSum z (bucket s p) := by
  have e (B : Side) : (B.map (fun c => poleRow p c.card*labelSum z c)).sum =
      -labelSum z (group B p).sum := by
    induction B using Multiset.induction_on with
    | empty => simp [labelSum,group]
    | cons c B ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih]
      by_cases h : p=c.card <;> simp [poleRow,group,h,D7.Zero.label_sum_add,add_comm]
  exact e _

lemma off_root (hp : 0 < p) :
    AtValue (slotRoot formalZ p) (starTilt formalZ) (-(formalZ^p)⁻¹) := by
  rw [←slotRoot_tilt hp]
  exact tilt_at _ _ (slotRoot_ne hp)

lemma off_zero (p : ℕ) : offFactor formalZ (-(formalZ^p)⁻¹) p=0 := by
  rw [offFactor,neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from D7.Zero.varY_ne _)),
    add_neg_cancel]

lemma off_other {p k : ℕ} (h : p≠k) : offFactor formalZ (-(formalZ^p)⁻¹) k≠0 := by
  intro eq
  have nz : formalZ≠0 := D7.Zero.varY_ne _
  apply h
  apply D7.Zero.independent_powers ℚ
  change formalZ^p=formalZ^k
  rw [offFactor,neg_mul,←sub_eq_add_neg,sub_eq_zero] at eq
  rw [←mul_inv_cancel_left₀ (pow_ne_zero p nz) (formalZ^k),←eq,mul_one]

def slotDen (p : ℕ) := offFactor (constY formalZ) (starTilt formalZ) p

lemma slotDen_zero {p : ℕ} (hp : 0<p) :
    AtValue (slotRoot formalZ p) (slotDen p) 0 := by
  rw [←off_zero p]
  exact (at_one _).add ((off_root hp).mul ((at_literal _ _).pow p))

lemma slotDen_phi {p : ℕ} (hp : 0<p) (k : ℕ) :
    AtValue (slotRoot formalZ p) (slotDen p*phi (constY formalZ) (starTilt formalZ) k)
      (poleRow p k) := by
  have x := (off_root hp).mul ((at_literal _ formalZ).pow k)
  by_cases h : p=k
  · subst k
    rw [poleRow,ite_eq_left rfl,phi,slotDen,mul_div_cancel₀ _
      ((tilt_regular D7.Zero.formalZ_ne formal_powers p hp).1)]
    rwa [neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from D7.Zero.varY_ne _))] at x
  have w := (slotDen_zero hp).mul (x.div ((at_one _).add x) (off_other h))
  rw [zero_mul] at w
  rw [poleRow,ite_eq_right h]
  exact w

lemma slotDen_rows {p : ℕ} (hp : 0<p) (s : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rowWeight (varY LabelField) (phi (constY formalZ) (starTilt formalZ)) s)
      (-labelSum (slotRoot formalZ p) (bucket s p)) := by
  rw [←D7.Zero.row_weight_scale,←pole_row]
  exact (at_var _).row_at _ _ (fun k _ => slotDen_phi hp k) s

end D7.RowRec
