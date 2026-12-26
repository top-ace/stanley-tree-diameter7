import D7.RowRecEdgeCut

/-!
# Separate terminal aggregates for different profiles

Shortening lowers the positive width by one. A last unequal table
entry therefore survives in the unshifted part, with nothing at the
next width to cancel it. This argument is independent of multiplicity.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (TypedTable ValidTable Oriented)
open Trunk (zeroRows widths)

lemma shortened_count (T : TypedTable) (p h i : ℕ) (hp : 0<p) :
    (shortened T).count ((p,h),i)=T.count ((p+1,h),i) := by
  induction T using Multiset.induction_on with
  | empty => simp [shortened,clip,lowerTable]
  | cons e T ih =>
    obtain ⟨⟨q,j⟩,k⟩ := e
    by_cases hq : 0<q-1
    · have he : shortened (((q,j),k) ::ₘ T)=((q-1,j),k) ::ₘ shortened T := by
        simp [shortened,clip,lowerTable,lowerEdge,hq]
      rw [he,Multiset.count_cons,Multiset.count_cons,ih]
      simp only [Prod.mk.injEq,show p=q-1 ↔ p+1=q by omega]
    have he : shortened (((q,j),k) ::ₘ T)=shortened T := by
      simp [shortened,clip,lowerTable,lowerEdge,hq]
    rw [he,Multiset.count_cons,ih]
    simp [show p+1≠q by omega]

variable {T U : TypedTable}

theorem shifted_injective (q : ValidTable T) (r : ValidTable U)
    (eq : shiftedCost T=shiftedCost U) : T=U := by
  have balance := shifted_relation q r eq
  let F := (T+U).toFinset.filter fun a => T.count a≠U.count a
  have mem (a : Trunk.Kind × ℕ) : a∈F ↔ T.count a≠U.count a := by
    rw [show F=_ from rfl,Finset.mem_filter]
    refine ⟨And.right, fun k => ⟨Multiset.mem_toFinset.mpr ?_,k⟩⟩
    by_contra h
    rw [Multiset.mem_add,not_or] at h
    exact k ((Multiset.count_eq_zero.mpr h.1).trans (Multiset.count_eq_zero.mpr h.2).symm)
  apply Multiset.ext.mpr
  intro a
  by_contra h
  obtain ⟨⟨⟨p,j⟩,k⟩,hF,large⟩ :=
    Finset.exists_max_image F (fun a => a.1.1) ⟨a,(mem a).mpr h⟩
  have bad := (mem _).mp hF
  have he := Multiset.mem_add.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hF).1)
  have hp : 0<p := he.elim (fun t => (q _ t).1) (fun u => (r _ u).1)
  have next : T.count ((p+1,j),k)=U.count ((p+1,j),k) := by
    by_contra hn
    exact Nat.not_succ_le_self p (large _ ((mem _).mpr hn))
  have step := congrArg (Multiset.count ((p,j),k)) balance
  rw [Multiset.count_add,Multiset.count_add,shortened_count T p j k hp,
    shortened_count U p j k hp,next] at step
  exact bad (add_left_cancel step).symm

lemma side_table_valid (s : Trunk.Side) : ValidTable (sideTable s) :=
  fun e he => ⟨(side_valid s e he).1,(side_valid s e he).2.2⟩

variable {s t u v : Trunk.Side}

theorem side_aggregates (m : Trunk.Match s t u v) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (ne : widths s≠widths t) :
    Deck.Good (Deck.bright s) (Deck.bright u) ∧ Deck.Good (Deck.bright t) (Deck.bright v) := by
  have left := shifted_injective (side_table_valid s) (side_table_valid u)
    (side_cost_eq (measured_zero m o l r ne))
  change Deck.edges (Deck.bright s)=Deck.edges (Deck.bright u) at left
  have both := (o.good m).2
  rw [Deck.edges_add,Deck.edges_add,left] at both
  exact ⟨⟨by rw [Deck.bright_types,Deck.bright_types,o.first.1],left⟩,
    ⟨by rw [Deck.bright_types,Deck.bright_types,o.second.1],add_left_cancel both⟩⟩

end D7.RowRec
