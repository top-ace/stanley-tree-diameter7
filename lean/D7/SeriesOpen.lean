import D7.SeriesChain

/-! # Interchanging the open polynomial variable and the scale -/
noncomputable section
open PowerSeries
namespace D7.Machine
open FD

variable {R : Type} [CommRing R]

abbrev Open (R : Type) [CommRing R] := Polynomial R
abbrev scalar : R⟦X⟧ →+* (Open R)⟦X⟧ := PowerSeries.map Polynomial.C

def turn : Polynomial (R⟦X⟧) →+* (Open R)⟦X⟧ :=
  Polynomial.eval₂RingHom scalar (C Polynomial.X)

lemma turn_C (a : R⟦X⟧) : turn (Polynomial.C a)=scalar a := by simp [turn]
lemma turn_X : turn (Polynomial.X : Polynomial (R⟦X⟧))=C Polynomial.X := by simp [turn]

lemma constant_scalar (a : R⟦X⟧) :
    constantCoeff (scalar a)=Polynomial.C (constantCoeff a) := by
  simpa only [coeff_zero_eq_constantCoeff] using coeff_map (Polynomial.C : R →+* Open R) 0 a

lemma linear_pull (p : (Open R)⟦X⟧) (a : R⟦X⟧) (L : Open R →ₗ[R] R) :
    lift L.toAddMonoidHom (scalar a*p)=a*lift L.toAddMonoidHom p := by
  apply PowerSeries.ext
  intro n
  rw [lift_coeff,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [lift_coeff,coeff_map]
  exact Hub.scalar L _ _

lemma linear_power (n : ℕ) (L : Open R →ₗ[R] R) :
    lift L.toAddMonoidHom (C Polynomial.X^n)=C (L (Polynomial.X^n)) := by
  apply PowerSeries.ext
  intro k
  rw [lift_coeff,←map_pow,coeff_C,coeff_C]
  split <;> simp

def read (y : ℕ → R) : (Open R)⟦X⟧ →+ R⟦X⟧ :=
  lift (Hub.psi y).toAddMonoidHom

def shut (u : R) (y : ℕ → R) : (Open R)⟦X⟧ →+ R⟦X⟧ :=
  read y + (AddMonoidHom.mulLeft (X*C u)).comp
    (PowerSeries.map Polynomial.constantCoeff).toAddMonoidHom

lemma shut_eq (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) :
    shut u y p=read y p+X*C u*PowerSeries.map Polynomial.constantCoeff p := rfl

lemma constant_shut (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) :
    constantCoeff (shut u y p)=Hub.psi y (constantCoeff p) := by
  rw [shut_eq,map_add,map_mul,map_mul,constantCoeff_X,zero_mul,zero_mul,add_zero,read,lift_const]
  rfl

lemma forget (a : R⟦X⟧) : PowerSeries.map Polynomial.constantCoeff (scalar a)=a := by
  apply PowerSeries.ext
  intro k
  rw [coeff_map,coeff_map]
  simp

lemma pull (u : R) (y : ℕ → R) (p : (Open R)⟦X⟧) (a : R⟦X⟧) :
    shut u y (scalar a*p)=a*shut u y p := by
  rw [shut_eq,shut_eq,read,linear_pull,map_mul,forget]
  ring

lemma shut_power (u : R) (y : ℕ → R) (n : ℕ) :
    shut u y (C Polynomial.X^n)=Hub.moments X (C u) (C ∘ y) n := by
  rw [shut_eq,read,linear_power,map_pow (PowerSeries.map Polynomial.constantCoeff),PowerSeries.map_C,
    show Polynomial.constantCoeff (Polynomial.X : Open R)=0 by simp,map_zero]
  by_cases h : n=0
  · subst n
    simp [Hub.psi,Hub.phi_one,Hub.moments]
  rw [Hub.psi,Hub.phi_power _ _ _ h,zero_pow h,mul_zero,add_zero,Hub.moments,ite_eq_right h]
  rfl

theorem specialize (u : R) (y : ℕ → R) (p : Polynomial (R⟦X⟧)) :
    Hub.phi X (C u) (C ∘ y) p=shut u y (turn p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | monomial i a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Hub.scalar,map_mul,turn_C,map_pow turn,turn_X,pull,
      shut_power,Hub.phi,Hub.on_power]

end D7.Machine
