import D7.StateMap

/-!
# The collapsed core at x = v = -1 and g = 0

Every non-leaf contributes one factor 1 - y^d z^h. The proof
computes the first two entries of each message. The third entry
cannot affect them at this specialization.
-/

noncomputable section
namespace D7.State
open D7.Edges

variable {K : Type} [CommRing K] (y z : K)

def factors (p : Multiset (ℕ × ℕ)) : K :=
  (p.map fun e => 1 - y ^ e.1 * z ^ e.2).prod

lemma factors_add (p q : Multiset (ℕ × ℕ)) :
    factors y z (p+q) = factors y z p * factors y z q := by
  rw [factors,Multiset.map_add,Multiset.prod_add]
  rfl

lemma factors_types {n : ℕ} (s : Multiset (Shape n)) :
    factors y z (types s) =
      (1-y^(label s).1*z^(label s).2) * factors y z (s.map (below n)).sum := by
  rw [types,factors,Multiset.map_cons,Multiset.prod_cons]
  rfl

def projected (n : ℕ) (b : Shape n) : Prop :=
  let w := message (-1) (-1) y z 0 n b
  w 0 = factors y z (below n b) ∧
  w 1 = (if arity n b = 0 then z else y) * w 0

lemma projection_step {n : ℕ} (ih : ∀ b : Shape n, projected y z n b)
    (s : Multiset (Shape n)) :
    let a := side (-1) (-1) y z 0 s
    a 0 = factors y z (s.map (below n)).sum ∧
    a 1 = y ^ (label s).1 * z ^ (label s).2 * a 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [side,factors,label]
  | cons b s h =>
    obtain ⟨i,j⟩ := ih b
    obtain ⟨k,l⟩ := h
    simp only [side,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,factors_add] at *
    constructor
    · rw [i,k]
    rw [j,l]
    by_cases he : arity n b = 0 <;> simp [label,he,pow_succ] <;> ring

lemma difference {n : ℕ} (ih : ∀ b : Shape n, projected y z n b)
    (s : Multiset (Shape n)) :
    side (-1) (-1) y z 0 s 0 - side (-1) (-1) y z 0 s 1 = factors y z (types s) := by
  obtain ⟨h,k⟩ := projection_step y z ih s
  rw [factors_types,k,h]
  ring

theorem project_message (n : ℕ) (b : Shape n) : projected y z n b := by
  induction n with
  | zero => simp [projected,below,arity,message,tip,factors]
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases he : b.card = 0
    · simp [projected,below,arity,message,tip,factors,he]
    simp only [projected,below,arity,message,he,ite_false]
    change transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 0 = factors y z (types b) ∧
      transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 1 =
      y * transfer (-1) (-1) y 0 (side (-1) (-1) y z 0 b) 0
    rw [←difference y z ih]
    constructor <;> simp [transfer] <;> ring

theorem project_core {n : ℕ} (s t : Multiset (Shape n)) :
    scaledCore (-1) (-1) y z 0 s t = y * factors y z (types s + types t) := by
  rw [factors_add,←difference y z (project_message y z n),←difference y z (project_message y z n)]
  simp [scaledCore,joined,Fin.sum_univ_three,vertex,transfer]
  ring

end D7.State

