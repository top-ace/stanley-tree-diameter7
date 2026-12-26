import D7.FirstBranch

/-!
# Two possible readings of the rising-product transform

A positive head retains all powers; at a bare head the sole loss is
the constant monomial. The coefficient domain may be a polynomial ring.
-/
noncomputable section
open Polynomial
namespace D7.Hub
open RowRec (rising transform)

variable {R : Type} [CommRing R] (x : ℕ → R)

def ladder (n : ℕ) := rising x 1 (n-1)

lemma ladder_one : ladder x 1=1 := by simp [ladder,rising]

lemma ladder_next (n : ℕ) (h : 0<n) :
    ladder x (n+1)=(X+C (x n))*ladder x n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [ladder,rising,Nat.add_sub_cancel,Finset.prod_range_succ,
      show 1+k=k+1 by omega]
    rw [mul_comm]

lemma follow_ladder : Follows X (ladder x) (C ∘ x) := ladder_next x

lemma ladder_prod {h : ℕ} (hh : 0<h) (n : ℕ) :
    ladder x (h+n)=ladder x h * rising x h n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [←Nat.add_assoc,ladder_next x _ (by omega),ih]
    simp only [rising,Finset.prod_range_succ]
    ring

lemma transform_mono (a : R) (n h : ℕ) :
    transform x h (monomial n a)=C a * rising x h n := by
  rw [RowRec.transform_apply,sum_monomial_index]
  simp

lemma positive_eval {h : ℕ} (hh : 0<h) (p : R[X]) :
    psi (ladder x) (X^h * p.map (C : R →+* R[X]))=ladder x h * transform x h p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add,mul_add,map_add,ha,hb,map_add,mul_add]
  | monomial n a =>
    rw [transform_mono,←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,mul_left_comm,←pow_add,scalar,psi,
      phi_power _ _ _ (by omega : h+n≠0),ladder_prod _ hh]
    ring

lemma bare_eval (p : R[X]) :
    psi (ladder x) (p.map (C : R →+* R[X]))=transform x 1 p.divX := by
  have he := positive_eval x (by decide : 0<1) p.divX
  rw [pow_one,ladder_one,one_mul,mul_comm] at he
  have hz : psi (ladder x) (C (C (p.coeff 0)))=0 := by
    simpa [psi,phi_one] using scalar (psi (ladder x)) (C (p.coeff 0)) 1
  conv_lhs => rw [←divX_mul_X_add p]
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
      map_add,hz,add_zero,he]

lemma map_form (c : Trunk.Row) :
    C (RowRec.form x c) = RowRec.form (C ∘ x) c := by
  simp [RowRec.form,map_multiset_sum]

lemma map_full (a : RowRec.Side) :
    (RowRec.full x a).map (C : R →+* R[X]) = RowRec.full (C ∘ x) a := by
  induction a using Multiset.induction_on with
  | empty => simp [RowRec.full,RowRec.product]
  | cons c a ih =>
    rw [RowRec.full,Multiset.map_cons,RowRec.product_cons,Polynomial.map_mul,
      Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_form,←RowRec.full,ih,
      RowRec.full,RowRec.full,Multiset.map_cons,RowRec.product_cons]

open Trunk

def first (s : Side) :=
  if leaves s=0 then RowRec.G x (zeroRows s)
  else RowRec.F (leaves s) x (zeroRows s)

theorem read_peak (s : Side) :
    psi (ladder x) (peak (C ∘ x) s)=rate (ladder x) (leaves s)*first x s := by
  rw [peak,←map_full,first,rate]
  by_cases h : leaves s=0
  · rw [ite_eq_left h,ite_eq_left h,h,pow_zero,one_mul,one_mul,bare_eval]
    rfl
  rw [ite_eq_right h,ite_eq_right h,positive_eval _ (Nat.pos_of_ne_zero h)]
  rfl

end D7.Hub
