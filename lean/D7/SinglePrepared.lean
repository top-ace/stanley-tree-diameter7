import D7.SingleResidue
import D7.ZeroPrivatePrepared

/-! # Section 12, including the individual marked row -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

lemma scaled_tips (d : ℕ) (c : Row) :
    tipShares formalZ (c.map (d*·))=tipShares (formalZ^d) c := by
  simp [tipShares,pow_mul]

lemma positive_scaled {c : Row} (p : ∀ i ∈ c, 0 < i) {d : ℕ} (hd : 0<d) :
    ∀ i ∈ c.map (d*·), 0 < i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
  exact Nat.mul_pos hd (p _ hj)

variable {s t u v : Trunk.Side} {j : Tag}

theorem Linked.direct_eq (e : Linked s t u v j) : direct t=direct v := by
  let _ := label_char_zero
  have hp : 0<(centreType t).1 := centre_positive e.trees.right
  have h := marked_obstruction hp e.ok.1 e.marked_pair
  have k := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  apply Multiset.map_injective (show Function.Injective ((centreType t).1 * · : ℕ → ℕ)
    from fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h)
  refine tipShares_inj (positive_scaled (fun _ => State.direct_pos t) hp)
    (positive_scaled (fun _ => State.direct_pos v) hp) ?_
  rw [←formalZ,scaled_tips,scaled_tips]
  exact k

theorem Free.recover (e : Free s t u v) : allChildren s t=allChildren u v := by
  by_cases h : 2≤(children t).card
  · exact e.branching h
  have ht := Multiset.card_pos.mpr e.trees.right
  obtain ⟨j,p⟩ := e.linked (by omega)
  exact Placed.recover ⟨e.placed,p.direct_eq⟩

theorem prepared_children (e : One s t u v) (p : Prepared s t u v) :
    allChildren s t=allChildren u v := by
  by_cases h : zeroRows t=0
  · exact Free.recover ⟨e,p,h⟩
  exact with_zero_child e p h

theorem isolated_children (e : One s t u v) (h : zeroRows s=0) :
    allChildren s t=allChildren u v :=
  prepared_children e (single_independent e h)

end D7.Single
