import D7.CoreBare

/-! # The next surviving term at a positive centre, including no zero children -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def litRest (i : ℕ) (W : RowRec.Side) (A B : Bag) :=
  C (b i)*(hit A B i W-ask i (H W)*normShift i A B)

variable {A B : Bag} {j i : ℕ} {W : RowRec.Side} {u : Stats}

lemma Data.lit_correction (d : Data W u) (hi : 0 < i) :
    Head (C (b i)*remainder plain i W u) W.card (u.B+u.A*z i) := by
  have h := (plain_low.toStream.second d hi).scale (b i)
  rwa [mul_add,mul_left_comm (b i),mul_comm (b i),yb,mul_one,mul_left_comm (b i),
    mul_comm (b i),←z_eq,Nat.add_zero] at h

lemma lit_identity (A B : Bag) (hi : 0 < i) (W : RowRec.Side) (u : Stats) :
    X*litRest i W A B = C (b i)*(X*remainder (hit A B) i W u-
      C (b i)*remainder plain i W u*markShift i A B) := by
  have h : C (b i)*C (y i)=(1:Poly) := by rw [←map_mul,mul_comm,yb,map_one]
  rw [litRest,remainder,remainder,hit_empty,plain,plain,ask_empty i hi,normShift]
  linear_combination -C (b i)*X*X^W.card*u.P*markShift i A B*h

lemma Moment.lit (e : Moment j A B) (d : Data W u) (hi : 0 < i) :
    Head (litRest i W A B) (W.card+j)
      (u.A*(b i*(responseAt A B (i+1)-z i*responseAt A B i))) := by
  apply head_drop
  have h := (d.lit_correction hi).mul (e.mark i)
  rw [←Nat.add_assoc] at h
  rw [lit_identity _ _ hi _ u]
  convert (((e.low.toStream.second d hi).shift.sub h).scale (b i)) using 1
  ring

end D7.Seat
