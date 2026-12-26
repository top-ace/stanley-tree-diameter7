import D7.RowRecCommon
import D7.RowRecMixed

/-!
# Successive homogeneous polynomial rings

The centre product uses the coordinates z_i, the common translation
variable w and the marked variable E. Each has degree one. Keeping
the last two as ordinary polynomials allows the two coefficients to
be extracted separately.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

structure Grading (R : Type) [CommRing R] where
  piece : ℕ → R → Prop
  zero : ∀ n, piece n 0
  one : piece 0 1
  add : ∀ {n a b}, piece n a → piece n b → piece n (a+b)
  sub : ∀ {n a b}, piece n a → piece n b → piece n (a-b)
  mul : ∀ {n m a b}, piece n a → piece m b → piece (n+m) (a*b)

variable (g : Grading R)

def Grading.fibre (n : ℕ) (p : R[X]) : Prop :=
  p.natDegree≤n ∧ ∀ d, d≤n → g.piece (n-d) (p.coeff d)

lemma Grading.sum {I : Type} (s : Finset I) (f : I → R) (n : ℕ)
    (h : ∀ i∈s, g.piece n (f i)) : g.piece n (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact g.zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact g.add (h _ (Finset.mem_insert_self ..)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma Grading.constant {n : ℕ} {x : R} (h : g.piece n x) : g.fibre n (C x) := by
  refine ⟨by simp,?_⟩
  intro d _
  rw [coeff_C]
  split
  next he => subst d; exact h
  exact g.zero _

lemma Grading.variable : g.fibre 1 X := by
  refine ⟨natDegree_X_le,?_⟩
  intro d _
  rw [coeff_X]
  split
  next he => subst d; exact g.one
  exact g.zero _

lemma Grading.product {n m : ℕ} {p q : R[X]} (f : g.fibre n p) (h : g.fibre m q) :
    g.fibre (n+m) (p*q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add f.1 h.1),?_⟩
  intro d _
  rw [coeff_mul]
  apply g.sum
  rintro ⟨i,j⟩ hmem
  have eq : i+j=d := Finset.mem_antidiagonal.mp hmem
  change g.piece _ (p.coeff i*q.coeff j)
  by_cases a : i≤n
  · by_cases b : j≤m
    · rw [show n+m-d=(n-i)+(m-j) by omega]
      exact g.mul (f.2 i a) (h.2 j b)
    rw [coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (lt_of_not_ge b)),mul_zero]
    exact g.zero _
  rw [coeff_eq_zero_of_natDegree_lt (f.1.trans_lt (lt_of_not_ge a)),zero_mul]
  exact g.zero _

def Grading.polys : Grading R[X] where
  piece := g.fibre
  zero := fun n => ⟨by simp,fun d _ => by rw [coeff_zero];exact g.zero _⟩
  one := by simpa only [map_one] using g.constant g.one
  add := fun f h => ⟨(natDegree_add_le _ _).trans (max_le f.1 h.1),fun d hd =>
    by rw [coeff_add]; exact g.add (f.2 d hd) (h.2 d hd)⟩
  sub := fun f h => ⟨(natDegree_sub_le _ _).trans (max_le f.1 h.1),fun d hd =>
    by rw [coeff_sub]; exact g.sub (f.2 d hd) (h.2 d hd)⟩
  mul := fun h k => g.product h k

def coordsGrade : Grading SeriesOps.MP where
  piece n f := f.IsHomogeneous n
  zero := MvPolynomial.isHomogeneous_zero _ _
  one := MvPolynomial.isHomogeneous_one _ _
  add := fun a b => a.add b
  sub := fun a b => a.sub b
  mul := fun a b => a.mul b

end D7.RowRec
