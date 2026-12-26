import D7.PairCollision

/-! # Two empty zero centres with equally many positive neighbours -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {s t u v : Side} {j k l : ℕ}

lemma types_zero {A B : Bag} (e : A.map childType=B.map childType) :
    slice 0 A=slice 0 B := by
  have r := congrArg (Multiset.map (fun i : Kind => (i.2,(0:Row)))) e
  rw [Multiset.map_map,Multiset.map_map] at r
  rw [slice_zero,slice_zero]
  exact r

lemma buds_card (s : Side) : (RowRec.buds s).card=(bright s).card := Multiset.card_map _ _

lemma same_card (e : slice 0 (bright s)=slice 0 (bright u)) :
    (RowRec.buds s).card=(RowRec.buds u).card := by
  rw [buds_zero,buds_zero] at e
  simpa only [Multiset.card_map] using congrArg Multiset.card e

lemma impact_small (h : Isolated s) (u : Side) (hj : 0<j) :
    (impact j s u).natDegree≤j := by
  rw [impact_empty h]
  exact (change_head s u hj).1

lemma impact_equal (h : Isolated s) (a : Seat.Fixed s u)
    (e : (bright s).card=(bright u).card) (j : ℕ) : (impact j s u).natDegree≤j := by
  by_cases t : j=0
  · subst j
    rw [impact_zero h a,form_eq,form_eq,buds_card,buds_card,e,add_sub_add_left_eq_sub,
      ←map_sub,natDegree_C]
  exact impact_small h u (Nat.pos_of_ne_zero t)

lemma collision_large (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v))
    (a : k=j+l+1) (b : coeffFree k s t u v*C (y 1)=impact j s u*impact l s v)
    (p : (impact j s u).natDegree≤j) (q : (impact l s v).natDegree≤l) : False := by
  have n := (natDegree_mul_le (p:=impact j s u) (q:=impact l s v)).trans (Nat.add_le_add p q)
  have r := coeff_eq_zero_of_natDegree_lt (p:=impact j s u*impact l s v) (n:=k) (by omega)
  rw [←b,coeff_mul_C] at r
  exact mul_ne_zero (coeff_ne g d) (y_ne _) r

theorem Common.equal_empty (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (e : slice 0 (bright s)=slice 0 (bright u))
    (same : (bright s).card=(bright v).card) : all s t=all u v := by
  by_contra ne
  obtain ⟨k,d⟩ := first_exists ne
  obtain ⟨j,ej⟩ := test_exists k s u
  obtain ⟨l,el⟩ := test_exists k s v
  obtain ⟨a,b⟩ := q.collision m h g d ej el
  have hj : 0<j := by
    by_contra! y
    have t := (ej.first (by omega)).2
    rw [show j=0 by omega] at t
    exact t e
  exact collision_large g d a b (impact_small h _ hj) (impact_equal h q.right' same l)

end D7.Seat
