import D7.RowRecPairChange

/-!
# Identical nonempty zero-row collections

The first total change would have to occur simultaneously with a
quadratic allocation effect. At that scale the latter has strictly
higher degree. Thus the pooled positive branches coincide.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows allChildren)
open Deck (bright slice)
open Seat (coeffFree freePart cross)
open Ordered (At)

variable {s t u v : Trunk.Side} {n k j l : ℕ}

lemma regular_cross (q : Seat.Common s t u v)
    (e : Deck.Below j (bright s) (bright u)) (f : Deck.Below l (bright s) (bright v))
    (d : Deck.Below k (Seat.all s t) (Seat.all u v)) (u₁ : n≤k) (u₂ : n≤j+1+(l+1)) :
    At n (cross s t-cross u v)
      (if n=j+1+(l+1) then allocationTerm j l s u v else 0) := by
  have h := (Seat.together_at d).lower (show n<k+1 by omega)
  rcases lt_or_eq_of_le u₂ with lt|rfl
  · simpa only [add_zero,mul_zero,map_zero,sub_zero,ite_eq_right lt.ne] using
      q.cross_at h ((Seat.split_at e f).lower lt) ((q.impact_at e f).lower lt)
  rw [ite_eq_left rfl]
  have z := q.cross_at h (Seat.split_at e f) (q.impact_at e f)
  rw [zero_add] at z
  exact z

lemma total_lower (g : Deck.Good (Seat.all s t) (Seat.all u v))
    (d : Deck.First k (Seat.all s t) (Seat.all u v)) (q : Seat.Common s t u v)
    (hs : leaves s=0) (nz : zeroRows s≠0) :
    (X*(coeffFree k s t u v*(Seat.G s*Seat.G t))).natDegree <
      (zeroRows s).card+((zeroRows s).card+k) := by
  obtain ⟨_,_,head⟩ := Seat.bare_head hs nz
  have pos : 0<k := Nat.pos_of_ne_zero fun eq => d.2 (g.low k (by omega))
  have bound := (line_head (Seat.free_line d.1 pos g)).1
  have size := Multiset.card_pos.mpr nz
  change (coeffFree k s t u v).natDegree≤k at bound
  rw [←q.right.known]
  exact lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le
    (natDegree_mul_le.trans (Nat.add_le_add bound
      (natDegree_mul_le.trans (Nat.add_le_add head.1 head.1)))))) (by omega)

lemma regular_impossible (m : Trunk.Match s t u v) (q : Seat.Common s t u v)
    (hs : leaves s=0) (nz : zeroRows s≠0) (g : Deck.Good (Seat.all s t) (Seat.all u v))
    (d : Deck.First k (Seat.all s t) (Seat.all u v))
    (e : Seat.Test k j s u) (f : Seat.Test k l s v) (hj : 0<j) : False := by
  have a := (Seat.free_change d.1).right (cross s t)
  rw [Seat.cross_const] at a
  change At k _ (coeffFree k s t u v*(Seat.G s*Seat.G t)) at a
  rcases lt_or_ge (j+1+(l+1)) k with early|late
  · have b := regular_cross q e.1 f.1 d.1 early.le le_rfl
    rw [ite_eq_left rfl] at b
    have z := ((a.lower early).add (b.left (freePart u v))).vanish (Seat.value_zero m)
    rw [Seat.free_const,one_mul,zero_add] at z
    exact allocation_ne hs nz (e.first (by omega)) (f.first (by omega)) hj z
  have b := regular_cross q e.1 f.1 d.1 le_rfl late
  have z := (a.add (b.left (freePart u v))).vanish (Seat.value_zero m)
  rw [Seat.free_const,one_mul] at z
  rcases lt_or_eq_of_le late with lt|rfl
  · rw [ite_eq_right lt.ne,add_zero,←q.right.known] at z
    have hn := Seat.G_ne (s:=s) (.inr nz)
    have p := (mul_eq_zero.mp z).resolve_right (mul_ne_zero hn hn)
    exact Seat.coeff_ne g d (by rw [p,coeff_zero])
  rw [ite_eq_left rfl] at z
  have h := congrArg (fun p : Symbol.Poly =>
    (X*p).coeff ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1))))) z
  rw [mul_add,coeff_add,coeff_eq_zero_of_natDegree_lt (total_lower g d q hs nz),
    zero_add,mul_zero,coeff_zero] at h
  exact allocation_high hs nz (e.first (by omega)) (f.first (by omega)) hj h

theorem MixedData.same_children (e : MixedData s t u v) (same : zeroRows s=zeroRows t) :
    allChildren s t=allChildren u v := by
  obtain ⟨r,h,heads⟩ := e.common same
  have q : Seat.Common s t u v := ⟨r,e.left,h⟩
  have first : slice 0 (bright s)=slice 0 (bright u) := by
    apply Seat.types_zero
    rw [Deck.bright_types,Deck.bright_types,heads]
  apply Seat.child_eq e.left e.right
  by_contra ne
  obtain ⟨k,d⟩ := Deck.first_exists ne
  obtain ⟨j,a⟩ := Seat.test_exists k s u
  obtain ⟨l,b⟩ := Seat.test_exists k s v
  have pos : 0<j := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact (a.first (by omega)).2 first
  exact regular_impossible e.trees q e.bare.1 e.nonempty.1 e.total d a b pos

end D7.RowRec
