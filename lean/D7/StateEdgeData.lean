import D7.StatePairExtract
import D7.StateLabels

/-!
# Degree pairs in a tree presented by two halves

Each noncentral vertex has one parent. Every centre has its partner
as parent for the degree calculation. Hence the arity is exactly
the original degree minus one. The central edge is inserted once.
-/

noncomputable section
namespace D7.State
open D7.Edges

def ends (a b : ℕ) : Ends := if a ≤ b then (a,b) else (b,a)

def under : (n : ℕ) → Shape n → EdgeList
  | 0, _ => 0
  | n+1, v =>
    let s : Multiset (Shape n) := v
    (s.map fun w => ends s.card (arity n w) ::ₘ under n w).sum

def within {n : ℕ} (s : Multiset (Shape n)) : EdgeList :=
  (s.map fun w => ends s.card (arity n w) ::ₘ under n w).sum

def degreePairs {n : ℕ} (s t : Multiset (Shape n)) : EdgeList :=
  ends s.card t.card ::ₘ (within s + within t)

lemma ends_le (a b : ℕ) : (ends a b).1 ≤ (ends a b).2 := by
  by_cases e : a ≤ b
  · rw [ends,ite_eq_left e]; exact e
  rw [ends,ite_eq_right e]; exact le_of_not_ge e

lemma within_ordered {n : ℕ} (h : ∀ w, ordered (under n w)) (s : Multiset (Shape n)) :
    ordered (within s) := by
  unfold within
  generalize s.card = d
  induction s using Multiset.induction_on with
  | empty => simp [ordered]
  | cons w s ih =>
    intro p hp
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add,Multiset.mem_cons] at hp
    rcases hp with (rfl|hp)|hp
    · exact ends_le _ _
    · exact h w p hp
    exact ih p hp

lemma under_ordered (n : ℕ) (v : Shape n) : ordered (under n v) := by
  induction n with
  | zero => simp [under,ordered]
  | succ n ih => exact within_ordered ih v

lemma pairs_ordered {n : ℕ} (s t : Multiset (Shape n)) : ordered (degreePairs s t) := by
  intro p hp
  rw [degreePairs,Multiset.mem_cons,Multiset.mem_add] at hp
  rcases hp with rfl|hp|hp
  · exact ends_le _ _
  · exact within_ordered (under_ordered n) s p hp
  exact within_ordered (under_ordered n) t p hp

variable (x y : ℚ)

lemma ends_score (a b : ℕ) : edgeScore x y (ends a b) = chance x y a * chance x y b := by
  by_cases h : a ≤ b <;> simp [edgeScore,ends,h,mul_comm]

lemma edgeSum_cons (a b : ℕ) (s : EdgeList) :
    edgeSum x y (ends a b ::ₘ s) = chance x y a * chance x y b + edgeSum x y s := by
  rw [edgeSum,Multiset.map_cons,Multiset.sum_cons,ends_score]
  rfl

lemma edgeSum_add (s t : EdgeList) :
    edgeSum x y (s+t) = edgeSum x y s + edgeSum x y t := by
  simp [edgeSum]

def childSum {n : ℕ} (s : Multiset (Shape n)) :=
  (s.map fun w => edgeSum x y (under n w)).sum

def childChance {n : ℕ} (s : Multiset (Shape n)) :=
  (s.map fun w => chance x y (arity n w)).sum

lemma within_sum {n : ℕ} (s : Multiset (Shape n)) :
    edgeSum x y (within s) = childSum x y s + chance x y s.card * childChance x y s := by
  unfold within
  generalize s.card = d
  induction s using Multiset.induction_on with
  | empty => simp [childSum,childChance,edgeSum]
  | cons w s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,edgeSum_add,edgeSum_cons,ih]
    simp only [childSum,childChance,Multiset.map_cons,Multiset.sum_cons]
    ring

end D7.State

