import D7.StateProjection

/-!
# Cancelling the original leaves

The perturbation x ↦ x+(1-z)t, g ↦ g+zt preserves the palette
relation and replaces the leaf factor by 1+x+g+t. Starting at the
collapsed point, its exact order recovers the leaf count. We may
then cancel at any point of the parameter space.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts Polynomial

variable {K : Type} [CommRing K] (x v y z g : K)

def fiber {n : ℕ} (s t : Multiset (Shape n)) : Polynomial K :=
  scaledCore (C x + (1-C z)*X) (C v) (C y) (C z) (C g + C z*X) s t

lemma fiber_zero {n : ℕ} (s t : Multiset (Shape n)) :
    eval 0 (fiber x v y z g s t) = scaledCore x v y z g s t := by
  change evalRingHom 0 (fiber x v y z g s t) = _
  rw [fiber,map_scaledCore]
  simp [evalRingHom]

variable {n : ℕ} {s t u w : Multiset (Shape n)}

theorem fiber_identity (h : cutTable s t = cutTable u w)
    (he : y * (1+v) + g = z * (1+x+g)) :
    (C (1+x+g) + X) ^ (leaves s + leaves t) * fiber x v y z g s t =
    (C (1+x+g) + X) ^ (leaves u + leaves w) * fiber x v y z g u w := by
  have hr : 1 + (C x + (1-C z)*X) + (C g + C z*X) = C (1+x+g) + X := by
    simp only [map_add,map_one]
    ring
  have he' : C y * (1 + C v) + (C g + C z*X) =
      C z * (1 + (C x + (1-C z)*X) + (C g + C z*X)) := by
    rw [hr,mul_add (C z),←map_mul,←he]
    simp only [map_add,map_mul,map_one,add_assoc]
  unfold fiber
  rw [←hr,←three_states _ _ _ _ _ he',←three_states _ _ _ _ _ he',h]

lemma exact_order [IsDomain K] {p q : Polynomial K} {m k : ℕ}
    (hp : eval 0 p ≠ 0) (h : X^m * p = X^k * q) : k ≤ m := by
  by_contra! hlt
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  rw [hd,pow_add,pow_succ,mul_assoc,mul_assoc] at h
  have e := mul_left_cancel₀ (pow_ne_zero m X_ne_zero) h
  apply hp
  rw [e]
  simp

lemma test_nonzero (hs : s ≠ 0) (ht : t ≠ 0) :
    eval 0 (fiber (-1) (-1) (2 : ℚ) 2 0 s t) ≠ 0 := by
  rw [fiber_zero,project_core]
  refine mul_ne_zero (by norm_num) (Multiset.prod_ne_zero ?_)
  intro h
  obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp h
  have hp : 0 < a.1 + a.2 := by
    rcases Multiset.mem_add.mp ha with h|h
    · exact types_pos hs h
    exact types_pos ht h
  rw [←pow_add,sub_eq_zero] at he
  exact (one_lt_pow₀ (show (1:ℚ)<2 by norm_num) hp.ne').ne he

theorem leaves_eq (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) : leaves s + leaves t = leaves u + leaves w := by
  have e := fiber_identity (-1) (-1) (2 : ℚ) 2 0 h (by norm_num)
  rw [add_neg_cancel,add_zero,map_zero,zero_add] at e
  exact le_antisymm (exact_order (test_nonzero hu hw) e.symm) (exact_order (test_nonzero hs ht) e)

theorem scaledCore_eq [IsDomain K] (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) (x v y z g : K)
    (he : y * (1+v) + g = z * (1+x+g)) :
    scaledCore x v y z g s t = scaledCore x v y z g u w := by
  have e := fiber_identity x v y z g h he
  rw [leaves_eq hs ht hu hw h] at e
  have hn : C (1+x+g) + X ≠ 0 := by
    simpa [sub_eq_add_neg,add_comm] using X_sub_C_ne_zero (-(1+x+g))
  have eq := mul_left_cancel₀ (pow_ne_zero _ hn) e
  rw [←fiber_zero,←fiber_zero,eq]

end D7.State

