import D7.CoreStreams

/-! # The next surviving term at a nonempty zero centre -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def Stats.linear (u : Stats) :=
  (u.A:Laurent)*u.B-u.P*u.F-((u.P+u.A:ℕ):Laurent)*(u.D:Laurent)*z 1
def Stats.beta (u : Stats) := (u.A:ℚ)*(u.D-u.P:ℚ)
def Stats.sum (u : Stats) := u.P+u.A

def bareRest (W : RowRec.Side) (u : Stats) (A B : Bag) :=
  (u.A:Poly)*hit A B 0 W-(u.sum:Poly)*ask 0 (H W)*normShift 1 A B

variable {A B : Bag} {j : ℕ} {W : RowRec.Side} {u : Stats}

lemma Data.linear_form (d : Data W u) : Linear u.linear := by
  rw [Stats.linear,mul_assoc]
  exact ((nat_linear d.linear.1 _).sub (nat_linear d.linear.2 _)).sub
    (nat_linear (nat_linear (linear_z 1) _) _)

lemma Data.evaluate (d : Data W u) :
    atOne u.linear=(u.A:ℚ)*u.P-((u.P:ℚ)+u.A)*u.D := by
  rw [Stats.linear,mul_assoc,map_sub,map_sub,at_nat,at_nat,at_nat,at_nat,
    at_z,d.eval.1,d.eval.2,Nat.cast_add]
  ring

lemma Data.linear_correction (d : Data W u) :
    Head (C (b 1)*correction plain (C (y 1)) W u) W.card (u.F+u.D*z 1) := by
  have h := d.bare_second.scale (b 1)
  rw [mul_add,mul_left_comm (b 1),mul_comm (b 1),yb,mul_one,mul_left_comm (b 1),
    mul_comm (b 1),←z_eq] at h
  simpa only [correction,plain_zero,mul_zero,zero_add] using h

lemma Data.plain_norm (d : Data W u) :
    Head (C (b 1)*plain 0 W) W.card (u.A:Laurent) := by
  have h := d.bare.scale (b 1)
  rwa [mul_left_comm,mul_comm (b 1),yb,mul_one] at h

lemma Moment.bare_identity (e : Moment j A B) (W : RowRec.Side) (u : Stats) :
    X*bareRest W u A B =
      (u.A:Poly)*correction (hit A B) (shifted 1 A B) W u -
      (u.sum:Poly)*(C (b 1)*correction plain (C (y 1)) W u*shifted 1 A B) -
      (u.sum:Poly)*(C (b 1)*plain 0 W*shifted 2 A B) := by
  have b : C (b 1)*C (y 1)=(1:Poly) := by rw [←map_mul,mul_comm,yb,map_one]
  rw [bareRest,normShift,shift_response,correction,correction,plain_zero,
    hit_empty,no_zero_shift e.pos e.left e.right,plain,Stats.sum,Nat.cast_add]
  linear_combination -(u.P+u.A:Poly)*u.A*X*X^W.card*shifted 1 A B*b

lemma Moment.bare (e : Moment j A B) (d : Data W u) :
    Head (X*bareRest W u A B) (W.card+j)
      (u.linear*responseAt A B 1+u.beta • responseAt A B 2) := by
  have h := ((nat_head (e.low.second0 d) u.A).sub
    (nat_head (d.linear_correction.mul (e.head 1)) u.sum)).sub
    (nat_head (d.plain_norm.mul (e.head 2)) u.sum)
  rw [e.bare_identity]
  convert h using 1
  rw [Stats.linear,Stats.beta,Stats.sum,mul_smul,sub_smul]
  simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Nat.cast_add]
  ring

end D7.Seat
