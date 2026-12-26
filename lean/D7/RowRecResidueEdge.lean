import D7.RowRecBoundary

/-! # Only the closed double selection remains at the boundary -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (P : UnitsAt R) (r : R)

def ratios (i : ℕ) := if 2 ≤ i then P.w (i+1)*P.b i else 0

def denom (i : ℕ) := if 2 ≤ i then P.b i else 0

def shiftedRatios (i : ℕ) := ratios P i-r

lemma dial_x : (dial P 0 r).x=shiftedRatios P r := by
  funext i
  simp only [dial,shiftedRatios,ratios]
  split_ifs <;> first | rfl | omega | simp

lemma dial_b : (dial P 0 r).b=denom P := by
  funext i
  simp only [dial,denom]
  split_ifs <;> first | rfl | omega

lemma dial_read (Q : R[X]) : Hub.psi (dial P 0 r).y Q=Q.coeff 1 := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,coeff_add,ha,hb]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Hub.scalar,coeff_C_mul_X_pow]
    by_cases hn : n=0
    · subst n
      simp [Hub.psi,Hub.phi_one]
    · rw [Hub.psi,Hub.phi_power _ _ _ hn]
      by_cases he : n=1
      · simp [dial,he]
      · simp [dial,he,Ne.symm he]

lemma dial_term (i : ℕ) : X^2 ∣ term (dial P 0 r) i := by
  rw [term,dial_b,denom]
  split
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow X ‹_›) _) _
  · simp

lemma dial_form (D : Row) : X^2 ∣ form (term (dial P 0 r)) D := by
  induction D using Multiset.induction_on with
  | empty => simp [form]
  | cons i D ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form]
    exact dvd_add (dial_term P r i) ih

def swing (x : ℕ → R) (f : Row → R) (W : Side) :=
  replaceOne (headFactor x) (fun c => C (f c)) W

def correctionTerm (W : Side) :=
  (swing (shiftedRatios P r) (pairWeight (dial P 0 r)) W).coeff 1

def divisor (W : Side) := (full (shiftedRatios P r) W).coeff 1

lemma replaced_above (W : Side) :
    X^2 ∣ replaceOne (headFactor (dial P 0 r).x) (revised (dial P 0 r)) W -
      swing (dial P 0 r).x (pairWeight (dial P 0 r)) W := by
  induction W using Multiset.induction_on with
  | empty => simp [swing,replace_empty]
  | cons c W ih =>
    rw [swing,replace_cons,replace_cons,add_sub_add_comm,←sub_mul,←mul_sub,
      revised,add_sub_cancel_left]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dial_form P r c) _) _)
      (dvd_mul_of_dvd_right ih _)

lemma closed_boundary (W : Side) (D : Row) :
    firstClosed (dial P 0 r) W D=correctionTerm P r W := by
  have above : X^2 ∣ firstOpen (dial P 0 r) W D -
      swing (dial P 0 r).x (pairWeight (dial P 0 r)) W := by
    rw [firstOpen,add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dial_form P r D) _) (replaced_above P r W)
  have he := X_pow_dvd_iff.mp above 1 (by decide)
  rw [coeff_sub,sub_eq_zero,dial_x] at he
  rw [firstClosed,dial_read,he,show (dial P 0 r).d=0 from rfl,zero_mul,zero_mul,add_zero]
  rfl

lemma whole_boundary (A B : Side) (L K : Row) :
    whole (dial P 0 r) A B L K=correctionTerm P r A*divisor P r B+
      divisor P r A*correctionTerm P r B := by
  rw [whole,closed_boundary,closed_boundary,dial_read,dial_read,dial_x,
    show (dial P 0 r).d=0 from rfl,zero_mul,add_zero]
  rfl

theorem CentralData.residue [IsDomain R] [CharZero R] [Algebra ℚ R] {s t u v : Trunk.Side}
    (e : CentralData s t u v) :
    correctionTerm P r (Trunk.zeroRows s)*divisor P r (Trunk.zeroRows t)+
      divisor P r (Trunk.zeroRows s)*correctionTerm P r (Trunk.zeroRows t)=
    correctionTerm P r (Trunk.zeroRows u)*divisor P r (Trunk.zeroRows v)+
      divisor P r (Trunk.zeroRows u)*correctionTerm P r (Trunk.zeroRows v) := by
  have h := e.boundary P r
  rwa [whole_boundary,whole_boundary] at h

end D7.RowRec
