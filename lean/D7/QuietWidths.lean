import D7.QuietCount

/-! # The complete width multiset at each of the two different heads -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single

variable {s t u v : Side} {b : Kind}

lemma tips_inv_inj {A B : Row} (h : 0<b.2) (ha : ∀ i ∈ A, 0 < i) (hb : ∀ i ∈ B, 0 < i)
    (n : A.card=B.card) (e : tipShares (scaleA b) A=tipShares (scaleA b) B) : A=B := by
  rw [opposite_tips h A ha,opposite_tips h B hb,n] at e
  apply Multiset.map_injective (show Function.Injective (b.2*· : ℕ → ℕ)
    from fun _ _ k => Nat.eq_of_mul_eq_mul_left h k)
  refine tipShares_inj (positive_scaled ha h) (positive_scaled hb h) ?_
  rw [←formalZ,scaled_tips,scaled_tips]
  exact sub_right_inj.mp e

lemma Paired.sizes (e : Paired s t u v) (h : State.bothLit s t) (d : direct s=direct u)
    (f : direct t=direct v) : widths s=widths u ∧ widths t=widths v := by
  have hp : 0<(centreType s).1 := centre_positive e.trees.left
  have hn : 0<(centreType s).2 := e.lit
  have w := e.reading _ hp hn
  have m := congrArg (tipShares (scaleA (centreType s))) (State.packet_weights e.trees h)
  have plus (x y : Row) (p : LabelField) :
      tipShares p (x+y)=tipShares p x+tipShares p y := by simp [tipShares]
  rw [plus,plus] at m
  have o : neighbourReading (centreType s) s + neighbourReading (centreType s) t =
      neighbourReading (centreType s) u + neighbourReading (centreType s) v := by
    unfold neighbourReading
    rw [d,f]
    linear_combination m
  obtain ⟨a,b⟩ := separate_counts (residue_diff _ (centreType t) hp e.distinct) o w
  rw [neighbourReading,neighbourReading,d,add_right_inj] at a
  rw [neighbourReading,neighbourReading,f,add_right_inj] at b
  exact ⟨tips_inv_inj hn (widths_positive _) (widths_positive _) (e.count h).1 a,
    tips_inv_inj hn (widths_positive _) (widths_positive _) (e.count h).2 b⟩

end D7.Quiet
