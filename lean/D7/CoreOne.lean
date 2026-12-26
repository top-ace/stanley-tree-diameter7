import D7.CoreCross

/-! # Positive pairing when one centre is bare and the other is lit -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {A B : Bag} {j : ℕ} {p : Poly}

theorem Relation.one (e : Relation j s t p A B) (a : leaves s=0)
    (ne : zeroRows s≠0) (h : leaves t≠0) : False := by
  obtain ⟨x,d⟩ := data_exists (zeroRows s)
  obtain ⟨y,f⟩ := data_exists (zeroRows t)
  have r := e.eliminate (bare_fits e.toMoment d a ne) (lit_fits e.toMoment f h)
  simp only [bareProfile,litProfile,Nat.cast_one,one_mul] at r
  let n := x.A*x.A*y.A
  have g : (y.P*x.linear)*responseAt A B 1+((y.P:ℚ)*x.beta) • responseAt A B 2=
      (n:ℚ) • (Pole.y 1*b (leaves t)*
        (responseAt A B (leaves t+1)-z (leaves t)*responseAt A B (leaves t))) := by
    rw [mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul]
    simp only [n,Nat.cast_mul]
    linear_combination r
  obtain ⟨m,b⟩ := e.toMoment.compensate e.nonzero (Nat.pos_of_ne_zero h)
    (nat_linear d.linear_form _) (Nat.cast_nonneg _) g
  exact d.excludes (positive s) ne (f.p_pos (positive t)) m b

lemma solve_regular (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (close : ∀ j, First j (bright s) (bright u) → Below j (bright t) (bright v) → False) :
    bright s=bright u ∧ bright t=bright v := by
  have every (k : ℕ) :
      slice k (bright s)=slice k (bright u) ∧ slice k (bright t)=slice k (bright v) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have e : Below k (bright s) (bright u) := fun j hj => (ih j hj).1
      have f : Below k (bright t) (bright v) := fun j hj => (ih j hj).2
      have z := first_regular m a b r q data e f
      have u1 : slice k (bright s)=slice k (bright u) :=
        not_ne_iff.mp (fun bad => close _ ⟨e,bad⟩ f)
      rw [all,all,Deck.plus,Deck.plus,u1] at z
      exact ⟨u1,add_left_cancel z⟩
  exact ⟨Deck.injective (fun k => (every k).1),Deck.injective (fun k => (every k).2)⟩

theorem one_centre (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (hs : leaves s=0) (ht : leaves t≠0) (data : Good (all s t) (all u v))
    (left : Good (bright s) (bright u)) : bright s=bright u ∧ bright t=bright v := by
  have q : Ready t := .inl ht
  by_cases ne : zeroRows s=0
  · have t' := data.1
    rw [all,all,Multiset.map_add,Multiset.map_add,left.1] at t'
    exact isolated m a b ⟨hs,ne⟩ q data left.1 (add_left_cancel t')
  have r : Ready s := .inr ne
  exact solve_regular m a b r q data
    (fun _ e f => (make_relation m a b r q data e f left).one hs ne ht)

theorem one_children (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (hs : leaves s=0) (ht : leaves t≠0) (data : Good (all s t) (all u v))
    (left : Good (bright s) (bright u)) : allChildren s t=allChildren u v := by
  obtain ⟨l,r⟩ := one_centre m a b hs ht data left
  exact child_eq a b (by rw [all,all,l,r])

end D7.Seat
