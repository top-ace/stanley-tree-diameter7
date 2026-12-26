import D7.RowRecUnmarked

/-!
# Different zero-row collections with an equal reciprocal sum

This reduction uses only the common shift tests and the actual mixed
coefficient identity. It allows the first change to be at level zero.
There is no prior identification of the positive types on each side.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (zeroRows leaves)
open Seat (responseAt)

attribute [local instance] Pole.char0

lemma scalar_multiple {P A : ℕ} (pos : 0<A) {F R S : Pole.Laurent}
    (eq : A*Pole.y 1 * R=F*(P*S+A*S)) :
    R=((P+A:ℚ)/A) • (F*Pole.b 1*S) := by
  have hn : (A:ℚ)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have hA : (A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr pos.ne'
  have t : (A:ℚ)*((P+A:ℚ)/A)=P+A := by field_simp
  apply mul_left_cancel₀ (mul_ne_zero hA (Seat.y_ne 1))
  rw [eq,mul_comm (A:Pole.Laurent) (Pole.y 1),mul_assoc]
  conv =>
    rhs
    rw [←nsmul_eq_mul A,←Nat.cast_smul_eq_nsmul ℚ,←mul_smul,t,add_smul,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  linear_combination -F*(P*S+A*S)*Pole.yb 1

variable {j : ℕ} {p : Symbol.Poly} {A B : Deck.Bag} {s t : Trunk.Side}

theorem normalized_impossible (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (ht : zeroRows t≠0) (diff : zeroRows s≠zeroRows t)
    (a : Pole.Layer j A) (b : Pole.Layer j B) (ne : A≠B)
    (low : Seat.markShift 0 A B=Seat.shifted 1 A B) (h : Seat.mixedEq s t 0 A B) : False := by
  obtain ⟨n,L⟩ := first_family (Seat.positive t) diff
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows t)
  have ha := d.a_pos (Seat.positive t) ht
  have hp := d.p_pos (Seat.positive t)
  have bad : (v.P+v.A:ℚ)/v.A≠1 := by
    rw [Ne,div_eq_iff (show (v.A:ℚ)≠0 by positivity),one_mul]
    exact ne_of_gt (lt_add_of_pos_left _ (by positivity))
  exact L.marked law a b ne bad
    (scalar_multiple ha (marked_comparison l r L d a b low h))

theorem equal_mixed_positive (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (diff : zeroRows s≠zeroRows t)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t)))
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B) (ne : A≠B)
    (h : Seat.mixedEq s t p A B) : False := by
  rw [equal_line l r hs ht eq line e h] at h
  exact normalized_impossible law l r ht diff e.left e.right ne
    (Seat.no_zero_shift e.pos e.left e.right) h

theorem equal_mixed_zero (plain : PlainLaw) (law : CommonLaw)
    (l : leaves s=0) (r : leaves t=0) (ht : zeroRows t≠0) (diff : zeroRows s≠zeroRows t)
    (a : Pole.Layer 0 A) (b : Pole.Layer 0 B) (ne : A≠B)
    (h : Seat.mixedEq s t 0 A B) : False := by
  obtain ⟨n,L⟩ := first_family (Seat.positive t) diff
  have low := zero_layer_shift a b (response_drop plain l r L a b h)
  exact normalized_impossible law l r ht diff a b ne low h

end D7.RowRec
