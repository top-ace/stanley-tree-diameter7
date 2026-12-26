import D7.RowRecStarIsolate

/-!
# Bounded polynomials at infinity

Replace Y by 1/W. If a polynomial in Y has a finite value at W=0,
successively subtract its constant term and divide by Y. This proves
that the original polynomial is constant, without any choice of a
leading coefficient.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open D7.Zero (RatY varY constY embedY formalZ LabelField typeValue neighbourPoly)

variable {K : Type} [Field K]

def reflectAt (K : Type) [Field K] : K[X] →+* RatY K :=
  eval₂RingHom ((embedY K).comp C) (varY K)⁻¹

lemma reflectAt_C (c : K) : reflectAt K (C c) = constY c := eval₂_C _ _

lemma reflectAt_X (K : Type) [Field K] : reflectAt K X = (varY K)⁻¹ := eval₂_X _ _

lemma reflectAt_step (p : K[X]) :
    reflectAt K p.divX = varY K * (reflectAt K p - constY (p.coeff 0)) := by
  have h := congrArg (reflectAt K) (X_mul_divX_add p)
  rw [map_add,map_mul,reflectAt_X,reflectAt_C] at h
  rw [←h,add_sub_cancel_right,mul_inv_cancel_left₀ (D7.Zero.varY_ne _)]

lemma reflectAt_const (n : ℕ) (p : K[X]) (c : K)
    (hp : ∀ i, n ≤ i → p.coeff i=0) (h : AtValue 0 (reflectAt K p) c) : p=C c := by
  induction n generalizing p c with
  | zero =>
    have e : p=0 := by ext i;rw [hp i (Nat.zero_le _),coeff_zero]
    rw [e,map_zero] at h
    rw [e,h.unique (at_zero _),map_zero]
  | succ n ih =>
    have f : AtValue 0 (reflectAt K p.divX) 0 := by
      rw [reflectAt_step]
      simpa only [zero_mul] using (at_var 0).mul (h.sub (at_literal _ _))
    have q := ih p.divX 0 (by intro i hi;rw [coeff_divX,hp (i+1) (by omega)]) f
    have u := (X_mul_divX_add p).symm
    rw [q,map_zero,mul_zero,zero_add] at u
    rw [u,reflectAt_C] at h
    rw [u,h.unique (at_literal _ _)]

lemma bounded_reflection {p : K[X]} {c : K} (h : AtValue 0 (reflectAt K p) c) : p=C c :=
  reflectAt_const (p.natDegree+1) p c (fun _ hi => coeff_eq_zero_of_natDegree_lt hi) h

lemma reflected_types (m : Multiset Trunk.Kind) :
    reflectAt LabelField (neighbourPoly m)=typeValue (varY LabelField)⁻¹ (constY formalZ) m := by
  simp [neighbourPoly,typeValue,map_multiset_sum,reflectAt_X,reflectAt_C,constY]

end D7.RowRec
