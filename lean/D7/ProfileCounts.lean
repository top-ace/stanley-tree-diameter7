import D7.Bounds
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Occupied positions after the one-dimensional reduction

Here h is the first order of change, m is the length of side A, and
a,b are the multiplicities at the unique active size p on side A.
The two indicators g,r describe activity on side B at p and nonzero
*total* change at p. In particular g=1,r=0 is allowed. The list xs
gives the multiplicities elsewhere on B at positions with nonzero
change. The w unused positions on B include all further sizes.
The values k=3,5,6 are the lower bounds from the small-row lemmas.
-/

namespace D7.Profiles

lemma sum_lower {xs : List ℕ} {k : ℕ} (hh : ∀ x ∈ xs, k ≤ x) :
    k*xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,Nat.mul_succ]
    have := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have := hh x (by simp)
    omega

lemma count_triples {xs : List ℕ} (hh : ∀ x ∈ xs, 3 ≤ x) :
    4*xs.length ≤ xs.sum + xs.count 3 := by
  induction xs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,List.count_cons]
    have := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
    have := hh x (by simp)
    by_cases h : x=3
    · simp [h]; omega
    · simp [h]; omega

lemma exact_sum {xs : List ℕ} {k n : ℕ} (hh : ∀ x ∈ xs, k ≤ x)
    (hn : xs.length=n) (hs : xs.sum=k*n) : xs=List.replicate n k := by
  subst n
  induction xs with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.sum_cons,Nat.mul_succ] at hs
    have head := hh x (by simp)
    have tail := fun y hy => hh y (List.mem_cons_of_mem x (l:=l) hy)
    have := sum_lower tail
    have xc : x=k := by omega
    rw [List.length_cons,List.replicate_succ,ih tail (by omega),xc,List.length_replicate]

lemma extra_one {xs : List ℕ} {k n : ℕ} (hh : ∀ x ∈ xs, k ≤ x)
    (hn : xs.length=n+1) (hs : xs.sum=k*(n+1)+1) :
    xs.Perm ((k+1)::List.replicate n k) := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x l ih =>
    rw [List.length_cons] at hn
    rw [List.sum_cons,Nat.mul_succ] at hs
    have head := hh x (by simp)
    have tail := fun y hy => hh y (List.mem_cons_of_mem x (l:=l) hy)
    have hl : l.length=n := by omega
    have h := sum_lower tail
    rw [hl] at h
    by_cases he : x=k+1
    · rw [he,exact_sum tail hl (by omega)]
    · have hx : x=k := by omega
      cases n with
      | zero =>
        have hnil : l=[] := List.length_eq_zero_iff.mp hl
        simp [hnil] at hs
        omega
      | succ n =>
        have e := ih tail hl (by omega)
        rw [List.replicate_succ,hx]
        exact (e.cons k).trans (List.Perm.swap _ _ _)

/-- Every assumption is an inequality or a restriction before polynomial
elimination. Inactive groups of size at most h are removable from the
row data but keep their full cost on side B. -/
structure Feasible (h k m a b g r w : ℕ) (xs : List ℕ) : Prop where
  size : h < m
  left : h ≤ a
  fits : a ≤ m
  activity : g ≤ 1
  numerator : r ≤ 1
  cancel : r=0 → g=1
  activeB : g=1 → h ≤ b
  prefixA : r=1 → h+1 ≤ a
  prefixB : r=1 → g=1 → h+1 ≤ b
  few : r=1 → g=0 → b≤h → k≤a
  minimum : ∀ x ∈ xs, k ≤ x
  positions : m-h+1 ≤ xs.length+r
  cost : b+xs.sum+w ≤ h*(xs.length+g)+(m-1)
  length : m ≤ b+xs.sum+w
  last : xs.length+r=m-h+1 → h<a → b≤h
  triples : h=2 → xs.count 3 ≤ 2
  tripleA : h=2 → a=3 → r=1 → g=0 → b≤h → xs.count 3 ≤ 1

end D7.Profiles
