import D7.StateDecode

/-!
# Recovering all vertex types of the first pruning

The input is the unmarked cut table. Neither the leaf count nor any
type data are assumed to be equal. Nonempty sides ensure that the
two endpoints really do survive the pruning.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts Polynomial

variable {n : ℕ} {s t u w : Multiset (Shape n)}

lemma types_add_pos (hs : s ≠ 0) (ht : t ≠ 0) :
    ∀ p ∈ types s + types t, 0 < p.1+p.2 := by
  intro p hp
  exact (Multiset.mem_add.mp hp).elim (types_pos hs) (types_pos ht)

theorem types_eq (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) : types s + types t = types u + types w := by
  apply factors_injective (types_add_pos hs ht) (types_add_pos hu hw)
  intro m
  have e := scaledCore_eq hs ht hu hw h (-1) (-1) (X : Polynomial ℚ) (X^m) 0 (by simp)
  rw [project_core,project_core] at e
  exact mul_left_cancel₀ X_ne_zero e

end D7.State

