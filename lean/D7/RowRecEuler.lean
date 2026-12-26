import D7.RowRecSmall

/-!
# Three rows: clearing logarithmic derivatives

For a monic row A use D_0=A' and
X D_k = C(sum of k-th powers) A + D_(k+1).
Every D_k has degree below the row length. This finite recurrence
translates the weighted moment equalities into one degree bound.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def euler (P : Poly) := X*derivative P

lemma euler_coeff (P : Poly) (i : ℕ) : (euler P).coeff i=(i:ℚ)*P.coeff i := by
  cases i with
  | zero => simp [euler]
  | succ i =>
    rw [euler,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma euler_bound (P : Poly) : (euler P).natDegree≤P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [euler_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

lemma row_cons (i : ℕ) (c : Row) :
    monicRow (i ::ₘ c) = (X-C (reciprocal i))*monicRow c := by
  simp [monicRow]

lemma power_cons (i : ℕ) (c : Row) (k : ℕ) :
    form (reciprocalPower k) (i ::ₘ c)=reciprocal i^k+form (reciprocalPower k) c := by
  simp [form,reciprocalPower]

lemma power_rests (c : Row) :
    ∃ D : ℕ → Poly, D 0=derivative (monicRow c) ∧
      (∀ k, X*D k=C (form (reciprocalPower k) c)*monicRow c+D (k+1)) ∧
      ∀ k, (X*D k).natDegree≤c.card := by
  induction c using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [monicRow],by simp [form],by simp⟩
  | cons i c ih =>
    obtain ⟨D,h0,step,deg⟩ := ih
    refine ⟨fun k => C (reciprocal i^k)*monicRow c+(X-C (reciprocal i))*D k,?_,?_,?_⟩
    · simp [h0,row_cons,derivative_mul]
    · intro k
      dsimp only
      rw [power_cons,row_cons,pow_succ,map_add,map_mul]
      linear_combination (X-C (reciprocal i))*step k
    · intro k
      rw [mul_add,mul_left_comm X (X-C (reciprocal i)),Multiset.card_cons]
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        have h := (natDegree_C_mul_le (reciprocal i^k) (monicRow c)).trans (monicRow_degree c).le
        rw [natDegree_X]; omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X_sub_C]
        have := deg k
        omega

def logNumerator (a b c : ℚ) (P Q R : Poly) : Poly :=
  C a*euler P*Q*R + C b*euler Q*P*R + C c*euler R*P*Q

lemma triple_degree {P Q R : Poly} {p : ℕ} (a : ℚ)
    (hP : P.natDegree≤p) (hQ : Q.natDegree≤p) (hR : R.natDegree≤p) :
    (C a*P*Q*R).natDegree≤3*p := by
  apply natDegree_mul_le.trans
  have h := (natDegree_C_mul_le a P).trans hP
  have he : (C a*P*Q).natDegree ≤ p+p := natDegree_mul_le.trans (Nat.add_le_add h hQ)
  omega

theorem log_bound {P Q R : Row} {p : ℕ} (hP : P.card=p) (hQ : Q.card=p)
    (hR : R.card=p) (a b c : ℚ)
    (mom : ∀ k, k<p → a*form (reciprocalPower k) P+b*form (reciprocalPower k) Q+
      c*form (reciprocalPower k) R=0) :
    (logNumerator a b c (monicRow P) (monicRow Q) (monicRow R)).natDegree≤2*p := by
  obtain ⟨D,d₀,d,hD⟩ := power_rests P
  obtain ⟨E,e₀,e,hE⟩ := power_rests Q
  obtain ⟨F,f₀,f,hF⟩ := power_rests R
  let H := fun k => C a*(X*D k)*monicRow Q*monicRow R +
    C b*(X*E k)*monicRow P*monicRow R + C c*(X*F k)*monicRow P*monicRow Q
  have start : H 0=logNumerator a b c (monicRow P) (monicRow Q) (monicRow R) := by
    simp only [H,d₀,e₀,f₀,logNumerator,euler]
  have step (k : ℕ) (hk : k<p) : X*H k=H (k+1) := by
    have hz := congrArg (C : ℚ →+* Poly) (mom k hk)
    simp only [map_add,map_mul,map_zero] at hz
    unfold H
    linear_combination C a*X*monicRow Q*monicRow R*d k +
      C b*X*monicRow P*monicRow R*e k + C c*X*monicRow P*monicRow Q*f k +
      X*monicRow P*monicRow Q*monicRow R*hz
  have advance (k : ℕ) (hk : k≤p) : X^k*H 0=H k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,ih (by omega),step k hk]
  have hdeg : (H p).natDegree≤3*p := by
    rw [hP] at hD
    rw [hQ] at hE
    rw [hR] at hF
    have p₁ := ((monicRow_degree P).trans hP).le
    have p₂ := ((monicRow_degree Q).trans hQ).le
    have p₃ := ((monicRow_degree R).trans hR).le
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (triple_degree a (hD p) p₂ p₃) (triple_degree b (hE p) p₁ p₃))
      (triple_degree c (hF p) p₁ p₂)
  rw [←start]
  by_cases h : H 0=0
  · simp [h]
  rw [←advance p le_rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at hdeg
  omega

end D7.RowRec
