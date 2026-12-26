import D7.EdgeSplit
import D7.Quadratic

/-!
# Weighted forest polynomials

The coefficient ring is ℚ[Y] and the outer indeterminate is g. All products
are multiset products, so repeated weights retain their multiplicities.
-/

noncomputable section
open Polynomial
namespace D7.Zero

abbrev R := Polynomial ℚ
abbrev B := Polynomial R
abbrev Weights := Multiset ℕ

def Positive (M : Weights) := ∀ p ∈ M, 0 < p

def factor (p : ℕ) : B := 1 + X * C (X^p : R)

def P (M : Weights) : B := (M.map factor).prod

def Q (M : Weights) : R := (M.map fun p => 1 - (X : R)^p).prod

def head (d : ℕ) (M : Weights) : R := X^d * Q M

def star (d : ℕ) (M : Weights) : B := P M + X * C (head d M)

def double (a b : ℕ) (M N : Weights) : B :=
  P M * P N + X * (C (head a M) * P N + C (head b N) * P M - C (head a M * head b N))

lemma power_inj {a b : ℕ} (h : (X : R)^a = X^b) : a = b := by
  simpa only [natDegree_X_pow] using congrArg natDegree h

@[simp] lemma P_zero : P 0 = 1 := by simp [P]

@[simp] lemma P_cons (p : ℕ) (M : Weights) : P (p ::ₘ M) = factor p * P M := by
  simp [P]

lemma P_add (M N : Weights) : P (M+N) = P M * P N := by simp [P]

@[simp] lemma Q_zero : Q 0 = 1 := by simp [Q]

@[simp] lemma Q_cons (p : ℕ) (M : Weights) : Q (p ::ₘ M) = (1 - X^p) * Q M := by
  simp [Q]

lemma Q_add (M N : Weights) : Q (M+N) = Q M * Q N := by simp [Q]

lemma Q_ne_zero {M : Weights} (hM : Positive M) : Q M ≠ 0 := by
  intro hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  have h : (X : R)^0 = X^p := by rw [pow_zero]; exact sub_eq_zero.mp he
  exact (hM p hp).ne (power_inj h)

lemma head_ne_zero (d : ℕ) {M : Weights} (hM : Positive M) : head d M ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (Q_ne_zero hM)

lemma head_mul (a b : ℕ) (M N : Weights) :
    head a M * head b N = X^(a+b) * Q (M+N) := by
  rw [head, head, Q_add, pow_add]
  ring

lemma double_swap (a b : ℕ) (M N : Weights) : double a b M N = double b a N M := by
  simp only [double, map_mul]
  ring

@[simp] lemma eval_P (M : Weights) : eval 0 (P M) = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih => simp [factor, ih]

lemma P_ne_zero (M : Weights) : P M ≠ 0 := by
  intro hz
  have h := eval_P M
  simp [hz] at h

lemma factor_ne_zero (p : ℕ) : factor p ≠ 0 := by
  simpa only [P_cons, P_zero, mul_one] using P_ne_zero (p ::ₘ 0)

lemma factor_degree_lt (p : ℕ) :
    (1 : B).natDegree < (X * C (X^p : R)).natDegree := by
  rw [natDegree_X_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))]
  simp

lemma P_degree (M : Weights) : (P M).natDegree = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, natDegree_mul (factor_ne_zero p) (P_ne_zero M), ih, factor,
        natDegree_add_eq_right_of_natDegree_lt (factor_degree_lt p),
        natDegree_X_mul (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))]
    simp [add_comm]

lemma P_leading (M : Weights) : (P M).leadingCoeff = X^M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, leadingCoeff_mul, ih, factor,
        leadingCoeff_add_of_degree_lt (degree_lt_degree (factor_degree_lt p))]
    simp [pow_add]

/-- The two variables are evaluated independently, first Y, then g. -/
def atPoint (y g : ℚ) : B →+* ℚ := eval₂RingHom (evalRingHom y) g

@[simp] lemma atPoint_C (y g : ℚ) (f : R) : atPoint y g (C f) = eval y f := by
  simp [atPoint]

@[simp] lemma atPoint_X (y g : ℚ) : atPoint y g X = g := by simp [atPoint]

def atRoot (y : ℚ) (r : ℕ) : B →+* ℚ := atPoint y (-(y^r)⁻¹)

lemma root_factor (y : ℚ) (r p : ℕ) :
    atRoot y r (factor p) = 1 - (y^r)⁻¹ * y^p := by
  simp [atRoot, factor, sub_eq_add_neg]

/-- Each such polynomial can be separated from any isolated-vertex factor
by one of the two reciprocal specializations of Y. -/
def Separated (F : B) : Prop :=
  ∀ r : ℕ, atRoot 2 r F ≠ 0 ∨ atRoot 2⁻¹ r F ≠ 0

lemma separated_one : Separated 1 := by
  intro r
  simp

lemma factor_root_iff {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (r p : ℕ) :
    atRoot y r (factor p) = 0 ↔ p = r := by
  have h0 : y ≠ 0 := by rcases hy with rfl|rfl <;> norm_num
  have hinj : Function.Injective (fun n : ℕ => y^n) := by
    have h₂ := (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
    rcases hy with rfl|rfl
    · exact h₂
    intro i j h
    simp only [inv_pow, inv_inj] at h
    exact h₂ h
  rw [root_factor, sub_eq_zero, eq_comm, inv_mul_eq_one₀ (pow_ne_zero _ h0)]
  exact hinj.eq_iff.trans eq_comm

lemma P_root_iff {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (r : ℕ) (M : Weights) :
    atRoot y r (P M) = 0 ↔ r ∈ M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, map_mul, mul_eq_zero, ih, factor_root_iff hy, Multiset.mem_cons, eq_comm (a:=p)]

lemma root_transfer {F G : B} {M N : Weights} (hG : Separated G)
    (h : P M * F = P N * G) : M ⊆ N := by
  intro r hr
  have step {y : ℚ} (hy : y = 2 ∨ y = 2⁻¹) (ne : atRoot y r G ≠ 0) : r ∈ N := by
    have e := congrArg (atRoot y r) h
    rw [map_mul, map_mul, (P_root_iff hy r M).mpr hr, zero_mul] at e
    exact (P_root_iff hy r N).mp ((mul_eq_zero.mp e.symm).resolve_right ne)
  rcases hG r with h₂|h₂
  · exact step (.inl rfl) h₂
  · exact step (.inr rfl) h₂

/-- Cancellation at a root is repeated one occurrence at a time. -/
theorem isolate_separation {F G : B} {M N : Weights} (hF : Separated F) (hG : Separated G)
    (h : P M * F = P N * G) : M = N ∧ F = G := by
  induction M using Multiset.induction_on generalizing N with
  | empty =>
    have hN : N = 0 := Multiset.subset_zero.mp (root_transfer hF h.symm)
    subst N
    simpa using h
  | cons p M ih =>
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem (root_transfer hG h (Multiset.mem_cons_self p M))
    rw [P_cons, P_cons, mul_assoc, mul_assoc] at h
    obtain ⟨rfl,e⟩ := ih (mul_left_cancel₀ (factor_ne_zero p) h)
    exact ⟨rfl,e⟩

theorem P_injective : Function.Injective P := by
  intro M N h
  exact (isolate_separation separated_one separated_one (congrArg (· * 1) h)).1

end D7.Zero
