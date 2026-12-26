import D7.RowRecCancel

/-!
# The possible extra coefficient at layer zero

For a positive layer the unshifted reading vanishes identically.
At layer zero the crossed identity has an extra power of w on only
one side. Its coefficient contains the ordinary reading of the first
family. This forces the same vanishing without an incidence hypothesis.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head)
open Seat (signal responseAt act)
open Trunk (zeroRows leaves)

attribute [local instance] Pole.char0

variable {j n : ℕ} {A B : Deck.Bag} {s t : Trunk.Side} {W : Side} {v : Seat.Stats}

lemma hit_raw (a : Pole.Layer j A) (b : Pole.Layer j B) (d : Seat.Data W v) (i : ℕ) :
    Head (Seat.hit A B i W) (W.card+j+1) (v.P*responseAt A B i) := by
  induction d generalizing i with
  | nil => rw [Seat.hit_empty]; simpa using mark_head a b i
  | @cons W v c d ih =>
    rw [Seat.hit_step,Multiset.card_cons,Seat.step,Nat.cast_mul,mul_assoc]
    have f := (Seat.form_head c).mul (ih i)
    rw [show 1+(W.card+j+1)=W.card+1+j+1 by omega] at f
    have e := (ih (i+1)).next
    rw [show W.card+j+1+1=W.card+1+j+1 by omega] at e
    simpa only [zero_add] using e.add f

lemma response_drop (law : PlainLaw) (l : leaves s=0) (r : leaves t=0)
    (L : FormLayer (discrepancy (zeroRows s) (zeroRows t)) n)
    (a : Pole.Layer j A) (b : Pole.Layer j B) (h : Seat.mixedEq s t 0 A B) :
    responseAt A B 0=0 := by
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows t)
  have raw := hit_raw a b d 0
  rw [←Seat.bare_act r] at raw
  have left := ((bare_G_head r d).mul (L.mark a b)).next
  have right := (L.ordinary.mul raw).shift
  rw [show (zeroRows t).card+(n+(j+1))+1=n+((zeroRows t).card+j+1)+1 by omega] at left
  have z := Seat.Head_vanish (right.sub left) (by
    rw [←closing_equation l r h,mul_assoc,sub_self])
  rw [sub_zero] at z
  have hn : (v.P:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (d.p_pos (Seat.positive t)).ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (L.plain law))).resolve_left hn

lemma zero_layer_shift (a : Pole.Layer 0 A) (b : Pole.Layer 0 B)
    (z : responseAt A B 0=0) : Seat.markShift 0 A B=Seat.shifted 1 A B := by
  have he : Seat.shifted 0 A B=0 := by
    have e := Seat.shifted_head a b 0
    ext1
    apply Finsupp.ext
    intro i
    rw [coeff_zero]
    rcases eq_zero_or_pos i with rfl|hi
    · exact e.2.trans z
    exact coeff_eq_zero_of_natDegree_lt (e.1.trans_lt hi)
  rw [Seat.shift_response,he,mul_zero,add_zero,zero_add]

lemma common_low (a : Pole.Layer j A) (b : Pole.Layer j B)
    (z : Seat.markShift 0 A B=Seat.shifted 1 A B) :
    Seat.Low (Seat.hit A B) j (responseAt A B) (responseAt A B 1) (responseAt A B 2)
      (Seat.shifted 1 A B) (Seat.shifted 2 A B) := by
  refine ⟨⟨Seat.hit_step A B,fun i _ => by rw [Seat.hit_empty];exact mark_head a b i⟩,
    ?_,?_,Seat.shifted_head a b 1,Seat.shifted_head a b 2⟩
  · rw [Seat.hit_empty,z];exact Seat.shifted_head a b 1
  rw [Seat.hit_empty,Seat.shift_response,add_comm]

lemma marked_comparison (l : leaves s=0) (r : leaves t=0)
    (L : FormLayer (discrepancy (zeroRows s) (zeroRows t)) n)
    (d : Seat.Data (zeroRows t) v) (a : Pole.Layer j A) (b : Pole.Layer j B)
    (z : Seat.markShift 0 A B=Seat.shifted 1 A B) (h : Seat.mixedEq s t 0 A B) :
    v.A*Pole.y 1 * readFace (discrepancy (zeroRows s) (zeroRows t)) n (responseAt A B)=
    readFace (discrepancy (zeroRows s) (zeroRows t)) n Pole.y *
      (v.P*responseAt A B 1+v.A*responseAt A B 1) := by
  have actHead := (common_low a b z).leading0 d
  rw [←Seat.bare_act r] at actHead
  have left := (bare_G_head r d).mul (L.mark a b)
  have right := (L.ordinary.mul actHead).shift
  rw [show (zeroRows t).card+(n+(j+1))=n+((zeroRows t).card+j)+1 by omega] at left
  apply sub_eq_zero.mp
  apply Seat.Head_vanish (left.sub right)
  rw [mul_assoc,closing_equation l r h,sub_self]

end D7.RowRec
