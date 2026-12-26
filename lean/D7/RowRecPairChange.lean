import D7.RowRecPairPeak

/-!
# Reading the pair through the common nonempty core

Multiplying by w keeps all degree indices additive. At the final
degree the product of the two separately closed effects contributes
only the zeroth-layer correction included in secondPeak.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (leaves zeroRows)
open Deck (bright slice Bag)
open Symbol (model ask Head)
open Seat (signal act)

variable {k j l : ℕ} {A B U V : Bag} {W : Side} {v : Seat.Stats}
variable {s t u w : Trunk.Side}

lemma marked_row (D : Symbol.Dual) (W : Side) (c : Row) (d : ℕ) :
    ask d (Seat.H (c ::ₘ W)*D) =
    ask (d+1) (Seat.H W*D)+Seat.form c*ask d (Seat.H W*D) := by
  rw [Seat.H_add,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma marked_head (D : Symbol.Dual) (r : ℕ → Pole.Laurent)
    (heads : ∀ d, Head (ask d D) k (r d)) (e : Seat.Data W v) (d : ℕ) :
    Head (ask d (Seat.H W*D)) (W.card+k) (v.P*r d) := by
  induction e generalizing d with
  | nil => rw [Seat.H_empty,one_mul];simpa using heads d
  | @cons W v c e ih =>
    rw [marked_row,Multiset.card_cons,Seat.step,Nat.cast_mul,mul_assoc]
    have f := (Seat.form_head c).mul (ih d)
    rw [show 1+(W.card+k)=W.card+1+k by omega] at f
    have h := (ih (d+1)).next
    rw [show W.card+k+1=W.card+1+k by omega] at h
    simpa only [zero_add] using h.add f

def interaction (s : Trunk.Side) (A B U V : Bag) :=
  Seat.G s*Hub.psi model.y (Seat.start s*(signal A B*signal U V)) - act s A B*act s U V

lemma interaction_head (hs : leaves s=0) (d : Seat.Data (zeroRows s) v)
    (a : Seat.Moment j A B) (b : Pole.Layer l U) (c : Pole.Layer l V) :
    Head (X*interaction s A B U V)
      ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1))))
      (secondPeak v.A v.P A B U V) := by
  have joint := marked_head _ _ (signal_heads a.left a.right b c) d 0
  rw [Seat.ask_zero,←Seat.start_zero hs] at joint
  have right := hit_raw b c d 0
  rw [←Seat.bare_act hs] at right
  have closed := ((bare_act_head hs d a).mul right).shift
  rw [show (zeroRows s).card+j+((zeroRows s).card+l+1)+1 =
    (zeroRows s).card+((zeroRows s).card+(j+1+(l+1))) by omega] at closed
  rw [interaction,mul_sub,←mul_assoc]
  exact ((bare_G_head hs d).mul joint).sub closed

def allocationTerm (j l : ℕ) (s u w : Trunk.Side) :=
  interaction s (slice j (bright s)) (slice j (bright u)) (slice l (bright s)) (slice l (bright w))

lemma allocation_high (hs : leaves s=0) (nz : zeroRows s≠0)
    (a : Deck.First j (bright s) (bright u)) (b : Deck.First l (bright s) (bright w))
    (hj : 0<j) :
    (X*allocationTerm j l s u w).coeff
      ((zeroRows s).card+((zeroRows s).card+(j+1+(l+1)))) ≠ 0 := by
  obtain ⟨v,d⟩ := Seat.data_exists (zeroRows s)
  have x : Seat.Moment j (slice j (bright s)) (slice j (bright u)) :=
    ⟨Pole.slice_layer (Machine.bright_valid _) _,Pole.slice_layer (Machine.bright_valid _) _,hj⟩
  have y := Pole.slice_layer (Machine.bright_valid s) l
  have z := Pole.slice_layer (Machine.bright_valid w) l
  exact (interaction_head hs d x y z).2.trans_ne (secondPeak_ne x.left x.right y z
    a.2 b.2 (d.a_pos (Seat.positive s) nz) (d.p_pos (Seat.positive s)))

lemma allocation_ne (hs : leaves s=0) (nz : zeroRows s≠0)
    (a : Deck.First j (bright s) (bright u)) (b : Deck.First l (bright s) (bright w))
    (hj : 0<j) : allocationTerm j l s u w ≠ 0 := by
  intro eq
  exact allocation_high hs nz a b hj (by rw [eq,mul_zero,coeff_zero])

end D7.RowRec
