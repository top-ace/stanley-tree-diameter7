import D7.DeckTransfer

/-!
# Logarithmic comparison without convergence or series logarithms

Use the Euler logarithmic derivative. Its coefficient in order j
is j times the logarithmic coefficient. Every division here is by
a series with constant term one, over an arbitrary commutative ring.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def E (a : R⟦X⟧) := X * derivative a
def inv1 (a : R⟦X⟧) := a.invOfUnit 1
def D (a : R⟦X⟧) := E a * inv1 a
def UnitAt (f : Row → R⟦X⟧) := ∀ c, constantCoeff (f c)=1

lemma E_coeff (a : R⟦X⟧) (n : ℕ) : coeff n (E a)=(n:R)*coeff n a := by
  cases n with
  | zero => simp [E,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [E,mul_comm,←pow_one (X : R⟦X⟧),coeff_mul_X_pow,coeff_derivative,Nat.cast_succ,mul_comm]

lemma E_sub (a b : R⟦X⟧) : E (a-b)=E a-E b := by simp only [E,map_sub,mul_sub]
lemma E_mul (a b : R⟦X⟧) : E (a*b)=E a*b+a*E b := by
  rw [E,E,E,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

variable {a b : R⟦X⟧} {f g : Row → R⟦X⟧}

lemma inv_mul (h : constantCoeff a=1) : inv1 a*a=1 := invOfUnit_mul _ _ h
lemma mul_inv (h : constantCoeff a=1) : a*inv1 a=1 := mul_invOfUnit _ _ h

lemma D_mul_self (ha : constantCoeff a=1) : D a*a=E a := by rw [D,mul_assoc,inv_mul ha,mul_one]

lemma D_const (a : R⟦X⟧) : constantCoeff (D a)=0 := by simp [D,E]

lemma D_mul (ha : constantCoeff a=1) (hb : constantCoeff b=1) :
    D (a*b)=D a+D b := by
  have h : constantCoeff (a*b)=1 := by rw [map_mul,ha,hb,mul_one]
  have e : (D a+D b)*(a*b)=E (a*b) := by
    rw [E_mul,add_mul,←mul_assoc,D_mul_self ha,mul_left_comm (D b),D_mul_self hb]
  rw [D,←e,mul_assoc,mul_inv h,mul_one]

lemma E_diff (f : Row → R⟦X⟧) (L c : Row) :
    diff L (fun s => E (f s)) c=E (diff L f c) := by
  induction L using Multiset.induction_on generalizing c with
  | empty => rw [empty,empty]
  | cons i L ih => rw [step,step,ih,ih,E_sub]

lemma Regular.euler (h : Regular f) : Regular (fun s => E (f s)) := by
  intro L c
  rw [E_diff,X_pow_dvd_iff]
  intro k hk
  rw [E_coeff,X_pow_dvd_iff.mp (h L c) _ hk,mul_zero]

lemma Regular.quot (hf : Regular f) (hg : Regular g) (h : UnitAt f) :
    Regular (fun c => g c*inv1 (f c)) :=
  reg_of_product hf h (fun c => by rw [mul_left_comm,mul_inv (h c),mul_one]) hg

lemma Regular.logarithmic (hf : Regular f) (h : UnitAt f) :
    Regular (fun c => D (f c)) := hf.quot hf.euler h

lemma equation (hf : Regular f) (h : UnitAt f) (L : Row) :
    conv (top f) (top (fun c => D (f c))) L = (L.card : R) * top f L := by
  rw [←top_mul hf (hf.logarithmic h)]
  have k : (fun c => f c*D (f c))=(fun c => E (f c)) := by
    funext c
    rw [mul_comm,D_mul_self (h c)]
  rw [k,top,E_diff,E_coeff,top]

lemma correction (ha : constantCoeff a=1) (hb : constantCoeff b=1) :
    E (a-b)=a*(D a-D b)+(a-b)*D b := by
  rw [E_sub,←D_mul_self ha,←D_mul_self hb]
  ring

lemma D_coeff {n : ℕ} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (hd : X^n ∣ a-b) (he : X^n ∣ D a-D b) :
    (n:R)*coeff n (a-b)=coeff n (D a-D b) := by
  have x := start (k:=0) (a:=a) (by simp) he
  have y := start (l:=0) (b:=D b) hd (by simp)
  rw [zero_add,coeff_zero_eq_constantCoeff,ha,one_mul] at x
  rw [add_zero,coeff_zero_eq_constantCoeff,D_const,mul_zero] at y
  rw [←E_coeff,correction ha hb,map_add,x,y,add_zero]

variable [IsDomain R] [CharZero R]

theorem D_low {j : ℕ} (ha : constantCoeff a=1) (hb : constantCoeff b=1)
    (e : X^j ∣ D a-D b) : X^j ∣ a-b := by
  rw [X_pow_dvd_iff]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hj
    by_cases hk : k=0
    · rw [hk,coeff_zero_eq_constantCoeff,map_sub,ha,hb,sub_self]
    have hx := D_coeff ha hb (n:=k) (X_pow_dvd_iff.mpr (fun i hi => ih i hi (hi.trans hj)))
      ((pow_dvd_pow X hj.le).trans e)
    rw [X_pow_dvd_iff.mp e k hj] at hx
    exact (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hk)

end D7.FD
