import D7.CutData

/-!
# Separation from the full cut coefficient table

No root is marked in the input table. The open component only serves
to compute it. Neither the order of the branches in an enumeration
nor the orientation of the distinguished edge is supplied by the input.
-/

noncomputable section
open Polynomial
namespace D7.Cuts
open D7.Edges

def rescale : P →+* P := compRingHom (X * q)

lemma rescale_X : rescale X = X * q := X_comp

lemma rescale_C (c : R) : rescale (C c) = C c := C_comp

lemma rescale_injective : Function.Injective rescale := by
  intro p r h
  have hz : (p-r).comp (X * q) = 0 := by
    change rescale (p-r) = 0
    rw [map_sub, h, sub_self]
  rcases comp_eq_zero_iff.mp hz with h0 | ⟨_,h0⟩
  · exact sub_eq_zero.mp h0
  · exfalso
    have he := congrArg (fun f : P => f.coeff 1) h0
    have hq : (1 : R) - y = 0 := by
      simpa [q, y', coeff_sub] using he
    have ht := congrArg (fun f : R => f.coeff 0) hq
    simp [y] at ht

/-- Make a new root and attach one edge per child. -/
def sprout {α : Type} (branch : α → Table) : List α → Table
  | [] => leaf
  | a :: l => graft (sprout branch l) (branch a)

def rooted : (n : ℕ) → Shape n → Table
  | 0, _ => leaf
  | n+1, s => sprout (rooted n) (Multiset.toList s)

def centre {n : ℕ} (s : Multiset (Shape n)) : Table :=
  sprout (rooted n) s.toList

def Good {n : ℕ} (s : Shape n) : Prop :=
  mass (rooted n s) = 1 ∧
  q * opened (rooted n s) + y' = rescale (code n s) ∧
  q * (outside (rooted n s) + y' * opened (rooted n s)) = rescale (exterior n s)

lemma leaf_values : mass leaf = 1 ∧ opened leaf = X ∧ outside leaf = 0 := by
  simp [mass, opened, outside, total, rootTerm, otherTerm, weight, keepMass, marks, leaf]

lemma sprout_values (n : ℕ) (ih : ∀ s : Shape n, Good s) (l : List (Shape n)) :
    let t := sprout (rooted n) l
    mass t = 1 ∧
    q * opened t = rescale (X * forest (n := n) (↑l)) ∧
    q * outside t = rescale (((↑l : Multiset (Shape n)).map (exterior n)).sum) := by
  obtain ⟨hm,ho,he⟩ := leaf_values
  induction l with
  | nil =>
    simp [sprout, hm, ho, he, forest, rescale_X, mul_comm q]
  | cons a l h =>
    obtain ⟨ma,oa,ea⟩ := ih a
    obtain ⟨ml,ol,el⟩ := h
    dsimp only [sprout]
    have coe : (↑(a :: l) : Multiset (Shape n)) = a ::ₘ (↑l : Multiset (Shape n)) := rfl
    rw [mass_graft, ma, ml, mul_one, opened_graft, outside_graft, ma, ml, mul_one,
      mul_one, one_mul, oa, coe]
    unfold forest at *
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨rfl, ?_, ?_⟩
    · rw [← mul_assoc, ol, ← map_mul]
      congr 1
      ring
    · rw [mul_add, el, ea, map_add, add_comm]

theorem rooted_values (n : ℕ) (s : Shape n) : Good s := by
  induction n with
  | zero =>
    obtain ⟨a,b,c⟩ := leaf_values
    simp [Good, rooted, a, b, c, Edges.code, exterior, rescale_X, rescale_C, y']
    constructor <;> ring
  | succ n ih =>
    change Multiset (Shape n) at s
    have hs := sprout_values n ih (Multiset.toList s)
    simp only [Multiset.coe_toList] at hs
    obtain ⟨hm, ho, he⟩ := hs
    unfold Good
    simp only [rooted, Edges.code, exterior]
    rw [hm, ho, map_add, rescale_C]
    refine ⟨rfl, rfl, ?_⟩
    rw [mul_add, he, mul_left_comm q, ho, map_add, mul_assoc (C y), map_mul (f := rescale) (C y),
      rescale_C]
    exact add_comm _ _

theorem centre_values {n : ℕ} (s : Multiset (Shape n)) :
    mass (centre s) = 1 ∧
    q * opened (centre s) = rescale (X * forest s) ∧
    q * outside (centre s) = rescale ((s.map (exterior n)).sum) := by
  simpa only [centre, Multiset.coe_toList] using sprout_values n (rooted_values n) s.toList

def cutTable {n : ℕ} (s t : Multiset (Shape n)) : Multiset Part :=
  data (graft (centre s) (centre t))

theorem value_from_cuts {n : ℕ} (s t : Multiset (Shape n)) :
    q * ((cutTable s t).map score).sum = rescale (value s t) := by
  obtain ⟨ms,os,es⟩ := centre_values s
  obtain ⟨mt,ot,et⟩ := centre_values t
  unfold cutTable value
  rw [read_data, opened_graft, outside_graft, ms, mt, mul_one, mul_one, one_mul,
    Multiset.map_add, Multiset.sum_add]
  simp only [map_add, map_mul, map_pow, rescale_C, rescale_X] at *
  rw [← es, ← et]
  unfold y' at *
  linear_combination (q * opened (centre t) + C y) * os +
    (X * q * rescale (forest s) + C y) * ot

/-- The ordinary cut data and the unassigned branch pool recover both sides. -/
theorem allocate {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s + t = u + v) (invariant : cutTable s t = cutTable u v) :
    s = u ∧ t = v ∨ s = v ∧ t = u := by
  apply separate s t u v pool
  apply rescale_injective
  rw [← value_from_cuts, ← value_from_cuts, invariant]

/-- All rooted branches left by deleting the two centres have height at most two. -/
theorem diameter_seven_allocation (s t u v : Multiset (Shape 2))
    (pool : s + t = u + v) (invariant : cutTable s t = cutTable u v) :
    s = u ∧ t = v ∨ s = v ∧ t = u :=
  allocate s t u v pool invariant

end D7.Cuts
