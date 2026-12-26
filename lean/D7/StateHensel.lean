import D7.StateLists

/-!
# A coefficient comparison for relatively prime groups

In ℚ[Y][T], both factors are normalized to one at Y=0. If their
constant terms in T are coprime and no later coefficient has larger
Y degree, equality of products through any order implies equality of
both factors through that order.
-/

noncomputable section
namespace D7.State
open Polynomial

def bounded (p : Bi) : Prop :=
  (∀ i, (p.coeff i).natDegree ≤ (eval 0 p).natDegree) ∧ collapse p = 1

lemma bounded.constant {p : Bi} (h : bounded p) : eval 0 (eval 0 p) = 1 := by
  have e := collapse_coeff p 0
  rw [h.2,AddMonoidAlgebra.coeff_one_zero,coeff_zero_eq_eval_zero p] at e
  exact e.symm

lemma bounded.ne {p : Bi} (h : bounded p) : eval 0 p ≠ 0 := by
  intro e
  have k := h.constant
  rw [e,eval_zero] at k
  exact zero_ne_one k

lemma bounded_one : bounded 1 := by
  constructor
  · intro i
    simp [coeff_one]
    split <;> simp
  simp [collapse]

lemma bounded.mul {p q : Bi} (hp : bounded p) (hq : bounded q) : bounded (p*q) := by
  constructor
  · intro n
    rw [eval_mul,natDegree_mul hp.ne hq.ne,coeff_mul]
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (add_le_add (hp.1 _) (hq.1 _))
  rw [collapse,Polynomial.map_mul,←collapse,←collapse,hp.2,hq.2,one_mul]

lemma lowest_product {p : Bi} {n : ℕ} (h : X^n ∣ p) (q : Bi) :
    (p*q).coeff n = p.coeff n * eval 0 q := by
  obtain ⟨w,rfl⟩ := h
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero (w*q),coeff_zero_eq_eval_zero w,eval_mul]

lemma step_dvd {p : Bi} {n : ℕ} (h : X^n ∣ p) (he : p.coeff n=0) : X^(n+1) ∣ p := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
  · rwa [e]
  exact X_pow_dvd_iff.mp h k e

lemma bounded_cancel {p q : Bi} (hp : bounded p) (hq : bounded q)
    (he : eval 0 p = eval 0 q) {n : ℕ} (hd : eval 0 p ∣ (p-q).coeff n) :
    (p-q).coeff n = 0 := by
  have hz : eval 0 ((p-q).coeff n) = 0 := by
    rw [←collapse_coeff,collapse,Polynomial.map_sub,←collapse,←collapse,hp.2,hq.2,sub_self,
      coeff_zero]
  have hl : ((p-q).coeff n).natDegree ≤ (eval 0 p).natDegree := by
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans (max_le (hp.1 _) ((hq.1 _).trans_eq (congrArg _ he.symm)))
  obtain ⟨w,hw⟩ := hd
  rw [hw] at hz hl ⊢
  rw [eval_mul,hp.constant,one_mul] at hz
  by_cases hw' : w=0
  · rw [hw',mul_zero]
  rw [natDegree_mul hp.ne hw'] at hl
  have heq := eq_C_of_natDegree_eq_zero (show w.natDegree=0 by omega)
  rw [coeff_zero_eq_eval_zero,hz,map_zero] at heq
  exact (hw' heq).elim

theorem coprime_lift {p q u v : Bi} (hp : bounded p) (hq : bounded q)
    (h₁ : eval 0 p = eval 0 q)
    (hc : IsCoprime (eval 0 p) (eval 0 u)) {n : ℕ} (h : X^n ∣ p*u-q*v) :
    X^n ∣ p-q ∧ X^n ∣ u-v := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,b⟩ := ih ((pow_dvd_pow X (Nat.le_succ n)).trans h)
    have e := X_pow_dvd_iff.mp h n (Nat.lt_succ_self _)
    rw [show p*u-q*v=(p-q)*u+(u-v)*q by ring,coeff_add,lowest_product a,lowest_product b,←h₁] at e
    have hd : eval 0 p ∣ (p-q).coeff n := by
      apply hc.dvd_of_dvd_mul_right
      rw [eq_neg_of_add_eq_zero_left e]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have f := bounded_cancel hp hq h₁ hd
    rw [f,zero_mul,zero_add] at e
    exact ⟨step_dvd a f, step_dvd b ((mul_eq_zero.mp e).resolve_right hp.ne)⟩

end D7.State

