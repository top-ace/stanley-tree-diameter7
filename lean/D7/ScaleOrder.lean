import D7.MarkedShift
import D7.RowRecOpen

/-! # Bookkeeping for the first possible scale coefficient -/
noncomputable section
open PowerSeries
namespace D7.Ordered
open Trunk Deck Symbol

variable {R : Type} [CommRing R]

structure At (j : ℕ) (p : R⟦X⟧) (r : R) : Prop where
  low : X^j ∣ p
  leading : coeff j p=r

variable {p q : R⟦X⟧} {m n : ℕ} {r s : R}

lemma zero_order (p : R⟦X⟧) : At 0 p (constantCoeff p) :=
  ⟨by simp,by rw [coeff_zero_eq_constantCoeff]⟩

lemma zero_at (n : ℕ) : At n (0:R⟦X⟧) 0 := ⟨dvd_zero _,map_zero _⟩

lemma At.add (a : At m p r) (b : At m q s) : At m (p+q) (r+s) :=
  ⟨dvd_add a.low b.low,by rw [map_add,a.leading,b.leading]⟩

lemma At.sub (a : At m p r) (b : At m q s) : At m (p-q) (r-s) :=
  ⟨dvd_sub a.low b.low,by rw [map_sub,a.leading,b.leading]⟩

lemma At.mul (a : At m p r) (b : At n q s) : At (m+n) (p*q) (r*s) :=
  ⟨by rw [pow_add]; exact mul_dvd_mul a.low b.low,
    by rw [FD.start a.low b.low,a.leading,b.leading]⟩

lemma At.left (a : At m p r) (q : R⟦X⟧) : At m (q*p) (constantCoeff q*r) := by
  simpa only [zero_add] using (zero_order q).mul a

lemma At.right (a : At m p r) (q : R⟦X⟧) : At m (p*q) (r*constantCoeff q) :=
  a.mul (zero_order q)

lemma At.lower (a : At m p r) (lt : n<m) : At n p 0 :=
  ⟨(pow_dvd_pow X lt.le).trans a.low,X_pow_dvd_iff.mp a.low _ lt⟩

lemma At.shift (a : At m p r) : At (m+1) (X*p) r := by
  refine ⟨?_,?_⟩
  · rw [pow_succ']
    exact mul_dvd_mul (dvd_refl _) a.low
  rw [mul_comm,←pow_one X,coeff_mul_X_pow,a.leading]

lemma raise (a : At m p 0) : X^(m+1) ∣ p := by
  rw [X_pow_dvd_iff]
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
  · exact X_pow_dvd_iff.mp a.low i h
  exact a.leading

lemma At.shut {p : PowerSeries (Polynomial R)} {r : Polynomial R}
    (a : At m p r) (u : R) (y : ℕ → R) :
    At m (Machine.shut u y p) (Hub.psi y r) := by
  have b : At m (Machine.read y p) (Hub.psi y r) := by
    refine ⟨FD.low_lift _ a.low,?_⟩
    rw [Machine.read,FD.lift_coeff,a.leading]
    rfl
  have h : At m (PowerSeries.map Polynomial.constantCoeff p) (Polynomial.constantCoeff r) := by
    refine ⟨?_,by rw [coeff_map,a.leading]⟩
    simpa only [map_pow,PowerSeries.map_X] using map_dvd
      (PowerSeries.map Polynomial.constantCoeff) a.low
  have t := ((h.left (X*C u))).add b
  simpa only [Machine.shut_eq,map_mul,constantCoeff_X,zero_mul,zero_add,add_comm] using t

lemma paired {a b c d : R⟦X⟧}
    (p : At m (a-c) r) (q : At m (b-d) s) :
    At m (a*b-c*d) (r*constantCoeff b+constantCoeff c*s) := by
  have z := (p.right b).add (q.left c)
  rwa [show (a-c)*b+c*(b-d)=a*b-c*d by ring] at z

lemma At.vanish (a : At m p r) (e : p=0) : r=0 := a.leading.symm.trans (by rw [e,map_zero])

lemma At.weaken (a : At m p r) : At m (X*p) 0 := a.shift.lower (Nat.lt_succ_self m)

end D7.Ordered
