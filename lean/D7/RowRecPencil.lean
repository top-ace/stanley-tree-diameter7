import D7.RowRecEuler

/-!
# Three rows: a polynomial pencil forced by the product

Write the rows as P+R+a, P+S+b, P and the competing rows as
P+R, P+S, P-c, with a+b+c=0. Their product identity gives
P(aR+bS-ab)=cRS. This avoids exponentiating a formal logarithm.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def weightLine (a b : ℚ) (R S : Poly) := C a*R+C b*S-C (a*b)

structure Pencil (P R S : Poly) (a b c : ℚ) : Prop where
  na : a≠0
  nb : b≠0
  nc : c≠0
  sum : a+b+c=0
  pn : P≠0
  rpos : 0<R.natDegree
  spos : 0<S.natDegree
  rl : R.natDegree<P.natDegree
  sl : S.natDegree<P.natDegree
  identity : (P+R+C a)*(P+S+C b)*P = (P+R)*(P+S)*(P-C c)
  bound : (logNumerator a b c (P+R+C a) (P+S+C b) P).natDegree ≤ 2*P.natDegree

variable {P R S : Poly} {a b c : ℚ}

lemma Pencil.reduced (e : Pencil P R S a b c) :
    P*weightLine a b R S = C c*R*S := by
  have h := congrArg (C : ℚ →+* Poly) e.sum
  simp only [map_add,map_zero] at h
  rw [weightLine,map_mul]
  linear_combination -e.identity + P*(P+R+S)*h

lemma Pencil.r_ne (e : Pencil P R S a b c) : R≠0 :=
  fun hz => (Nat.ne_of_gt e.rpos) (by rw [hz,natDegree_zero])

lemma Pencil.s_ne (e : Pencil P R S a b c) : S≠0 :=
  fun hz => (Nat.ne_of_gt e.spos) (by rw [hz,natDegree_zero])

lemma Pencil.line_ne (e : Pencil P R S a b c) : weightLine a b R S≠0 := by
  intro hz
  have h := e.reduced
  rw [hz,mul_zero] at h
  exact mul_ne_zero (mul_ne_zero (C_eq_zero.not.mpr e.nc) e.r_ne) e.s_ne h.symm

lemma Pencil.degree (e : Pencil P R S a b c) :
    P.natDegree+(weightLine a b R S).natDegree=R.natDegree+S.natDegree := by
  have h := congrArg natDegree e.reduced
  rwa [natDegree_mul e.pn e.line_ne,natDegree_mul (mul_ne_zero
    (C_eq_zero.not.mpr e.nc) e.r_ne) e.s_ne,natDegree_C_mul e.nc] at h

lemma Pencil.equal_degree (e : Pencil P R S a b c) : R.natDegree=S.natDegree := by
  have hd := e.degree
  have h₁ := e.rl
  have h₂ := e.sl
  rw [weightLine,natDegree_sub_C] at hd
  rcases lt_trichotomy R.natDegree S.natDegree with lt|eq|gt
  · rw [natDegree_add_eq_right_of_natDegree_lt (by
      rw [natDegree_C_mul e.na,natDegree_C_mul e.nb]; exact lt),natDegree_C_mul e.nb] at hd
    omega
  · exact eq
  · rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C_mul e.nb,natDegree_C_mul e.na]; exact gt),natDegree_C_mul e.na] at hd
    omega

def lowPart (a b c : ℚ) (P R S : Poly) :=
  C (a*b)*P + C (a*c)*(P+S+C b) + C (b*c)*(P+R+C a) - C (a*b*c)

def highPart (a b : ℚ) (P R S : Poly) :=
  P*euler (weightLine a b R S) +
    C a*euler R*(S+C b) + C b*euler S*(R+C a)

lemma Pencil.split (e : Pencil P R S a b c) :
    logNumerator a b c (P+R+C a) (P+S+C b) P =
      euler P*lowPart a b c P R S + P*highPart a b P R S := by
  simp only [logNumerator,lowPart,highPart,euler,weightLine,map_add,map_sub,derivative_C,
    derivative_mul,map_mul]
  linear_combination X*derivative P*e.identity

lemma Pencil.low_degree (e : Pencil P R S a b c) :
    (lowPart a b c P R S).natDegree ≤ P.natDegree := by
  rw [lowPart,natDegree_sub_C]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _)
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt e.sl]
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt e.rl]

lemma Pencil.high_degree (e : Pencil P R S a b c) :
    (highPart a b P R S).natDegree ≤ P.natDegree := by
  by_cases hz : highPart a b P R S=0
  · simp [hz]
  have h : (P*highPart a b P R S).natDegree ≤ 2*P.natDegree := by
    rw [eq_sub_of_add_eq' e.split.symm]
    apply sub_degree e.bound
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (euler_bound P) e.low_degree)
  rw [natDegree_mul e.pn hz] at h
  omega

end D7.RowRec
