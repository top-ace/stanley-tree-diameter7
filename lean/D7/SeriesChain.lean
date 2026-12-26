import D7.SeriesJoin
import D7.StarProduct

/-! # Transporting regular families through additive coefficient maps -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R S : Type} [CommRing R] [CommRing S]

def lift (L : R →+ S) : R⟦X⟧ →+ S⟦X⟧ where
  toFun p := PowerSeries.mk (fun k => L (coeff k p))
  map_zero' := PowerSeries.ext fun n => by simp
  map_add' p q := PowerSeries.ext fun n => by simp

lemma lift_coeff (L : R →+ S) (p : R⟦X⟧) (k : ℕ) :
    coeff k (lift L p)=L (coeff k p) := coeff_mk k (fun i => L (coeff i p))

lemma lift_const (L : R →+ S) (p : R⟦X⟧) :
    constantCoeff (lift L p)=L (constantCoeff p) := by
  simpa only [coeff_zero_eq_constantCoeff] using lift_coeff L p 0

lemma lift_map (σ : R →+* S) :
    lift σ.toAddMonoidHom=(PowerSeries.map σ).toAddMonoidHom := by
  apply AddMonoidHom.ext
  intro p
  apply PowerSeries.ext
  intro k
  rw [lift_coeff,RingHom.toAddMonoidHom_eq_coe]
  exact (coeff_map σ k p).symm

lemma diff_map (L : R →+ S) (f : Row → R) (T c : Row) :
    diff T (fun d => L (f d)) c=L (diff T f c) := by
  induction T using Multiset.induction_on generalizing c with
  | empty => rw [empty,empty]
  | cons i T ih => rw [step,step,ih,ih,map_sub]

lemma low_lift (L : R →+ S) {p : R⟦X⟧} {k : ℕ} (h : X^k ∣ p) :
    X^k ∣ lift L p := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [lift_coeff,X_pow_dvd_iff.mp h i hi,map_zero]

lemma Regular.transport {f : Row → R⟦X⟧} (h : Regular f) (L : R →+ S) :
    Regular (fun c => lift L (f c)) := by
  intro T c
  rw [diff_map]
  exact low_lift L (h _ _)

lemma top_lift (L : R →+ S) (f : Row → R⟦X⟧) (T : Row) :
    top (fun c => lift L (f c)) T=L (top f T) := by
  rw [top,diff_map,lift_coeff,top]

lemma Regular.change {f : Row → R⟦X⟧} (h : Regular f) (σ : R →+* S) :
    Regular (fun c => PowerSeries.map σ (f c)) := by
  have e := h.transport σ.toAddMonoidHom
  rw [lift_map] at e
  exact e

lemma top_change (σ : R →+* S) (f : Row → R⟦X⟧) (T : Row) :
    top (fun c => PowerSeries.map σ (f c)) T=σ (top f T) := by
  have e := top_lift σ.toAddMonoidHom f T
  rw [lift_map] at e
  exact e

def linear (q : ℕ → R) (i : ℕ) := 1+X*C (q i)
def chain (r : R) (q : ℕ → R) (c : Row) := C r*(c.map (linear q)).prod

lemma chain_const (r : R) (q : ℕ → R) (c : Row) :
    constantCoeff (chain r q c)=r := by
  simp [chain,map_multiset_prod,Multiset.map_map,linear,Function.comp_def]

lemma chain_diff (r : R) (q : ℕ → R) (T c : Row) :
    diff T (chain r q) c = X^T.card * C (T.map q).prod * chain r q c := by
  induction T using Multiset.induction_on with
  | empty => simp [empty]
  | cons i T ih =>
    have h : (fun s => chain r q (i ::ₘ s)-chain r q s)=
        (fun s => (X*C (q i))*chain r q s) := by
      funext c
      simp only [chain,Multiset.map_cons,Multiset.prod_cons,linear]
      ring
    rw [extension,h,scalar,ih,Multiset.card_cons,pow_succ,Multiset.map_cons,Multiset.prod_cons,map_mul]
    ring

lemma reg_chain (r : R) (q : ℕ → R) : Regular (chain r q) := by
  intro T c
  rw [chain_diff,mul_assoc]
  exact dvd_mul_right _ _

lemma top_chain (r : R) (q : ℕ → R) (T : Row) :
    top (chain r q) T=r*(T.map q).prod := by
  rw [top,chain_diff,mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff,map_mul,chain_const,constantCoeff_C,mul_comm]

end D7.FD
