import D7.CoreStreamLow

/-! # Specializing the common recursion to the two genuine centre readings -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Deck

def plain : Readout := fun i W => X*ask i (H W)
def signal (A B : Bag) := FD.delta A B (Machine.marked model)
def hit (A B : Bag) : Readout := fun i W => ask i (H W*signal A B)
def responseAt (A B : Bag) (i : ℕ) := FD.delta A B (R i)

lemma plain_low : Low plain 0 y 0 0 (C (y 1)) 0 := by
  constructor
  · constructor
    · intro i c W
      simp only [plain,ask_step]
      ring
    intro i hi
    rw [plain,ask_empty _ hi]
    exact (head_C _).shift
  · simp [plain,H_empty,ask,Hub.psi,Hub.phi_one,Head]
  · rw [plain,ask_empty _ (by decide),add_zero]
  · exact head_C _
  · exact head_zero _

variable {A B : Bag} {j : ℕ} {W : RowRec.Side} {u : Stats}

lemma hit_empty (i : ℕ) (A B : Bag) : hit A B i 0=markShift i A B := by
  rw [hit,H_empty,one_mul,signal,FD.delta,ask_sub,ask_total,ask_total];rfl

lemma hit_step (A B : Bag) (i : ℕ) (c : Row) (W : RowRec.Side) :
    hit A B i (c ::ₘ W)=hit A B (i+1) W+form c*hit A B i W := by
  rw [hit,H_add,hit,hit,ask,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

structure Moment (j : ℕ) (A B : Bag) : Prop where
  left : Layer j A
  right : Layer j B
  pos : 0<j

lemma Moment.head (e : Moment j A B) (i : ℕ) :
    Head (shifted i A B) j (responseAt A B i) := shifted_head e.left e.right i

lemma Moment.mark (e : Moment j A B) (i : ℕ) :
    Head (markShift i A B) (j+1) (responseAt A B i) := by
  rw [shift_response]
  simpa only [zero_add] using (e.head (i+1)).next.add (e.head i).shift

lemma Moment.low (e : Moment j A B) :
    Low (hit A B) j (responseAt A B) (responseAt A B 1) (responseAt A B 2)
      (shifted 1 A B) (shifted 2 A B) := by
  refine ⟨⟨hit_step A B,fun i _ => by rw [hit_empty];exact e.mark i⟩,?_,?_,e.head 1,e.head 2⟩
  · rw [hit_empty,no_zero_shift e.pos e.left e.right];exact e.head 1
  rw [hit_empty,shift_response,add_comm]

lemma plain_zero : plain 0 0=0 := by simp [plain,H_empty,ask,Hub.psi,Hub.phi_one]

lemma Data.bare (d : Data W u) :
    Head (plain 0 W) W.card (u.A*y 1) := by
  simpa only [mul_zero,zero_add,Nat.add_zero] using plain_low.leading0 d

lemma Data.high (d : Data W u) {i : ℕ} (hi : 0 < i) :
    Head (ask i (H W)) W.card (u.P*y i) := by rw [d.prod];exact ask_head _ _ hi

lemma Data.bare_second (d : Data W u) :
    Head (X*(plain 0 W-X^W.card*((u.A:Poly)*C (y 1)))) W.card (u.F*y 1+u.D*y 2) := by
  simpa only [correction,plain_zero,mul_zero,zero_add,add_zero] using plain_low.second0 d

end D7.Seat
