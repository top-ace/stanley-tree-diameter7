import D7.CoreStats

/-! # A common row recursion for a closure and a marked closure -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole

abbrev Readout := ℕ → RowRec.Side → Poly

structure Stream (T : Readout) (j : ℕ) (r : ℕ → Laurent) : Prop where
  next : ∀ i c W, T i (c ::ₘ W)=T (i+1) W+form c*T i W
  seed : ∀ i, 0 < i → Head (T i 0) (j+1) (r i)

def remainder (T : Readout) (i : ℕ) (W : RowRec.Side) (u : Stats) :=
  T i W-X^W.card*((u.P:Poly)*T i 0)

lemma simple_degree (n : ℕ) (p : Poly) (a : Laurent) (e : Head p n a) (k : ℕ) :
    Head (X^k*p) (k+n) a := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add]
    exact ih.shift

variable {W : RowRec.Side} {u : Stats} {j i : ℕ} {r : ℕ → Laurent} {T : Readout}

lemma Stream.leading (g : Stream T j r) (d : Data W u) (hi : 0 < i) :
    Head (T i W) (W.card+j+1) (u.P*r i) := by
  induction d generalizing i with
  | nil => simpa using g.seed i hi
  | @cons W u c d ih =>
    rw [g.next,Multiset.card_cons,step,Nat.cast_mul,mul_assoc]
    have f := (form_head c).mul (ih hi)
    rw [show 1+(W.card+j+1)=W.card+1+j+1 by omega] at f
    have e := (ih (i:=i+1) (by omega)).next
    rw [show W.card+j+1+1=W.card+1+j+1 by omega] at e
    simpa only [zero_add] using e.add f

lemma Stream.remainder_eq (g : Stream T j r) (u : Stats) (W : RowRec.Side) (i : ℕ) (c : Row) :
    remainder T i (c ::ₘ W) (step c u) = T (i+1) W +
      (c.card:Poly)*(X*remainder T i W u)+C (display c)*T i W := by
  rw [remainder,g.next,form_eq,step,Multiset.card_cons,Nat.cast_mul,pow_succ,remainder]
  ring

lemma Stream.second (g : Stream T j r) (d : Data W u) (hi : 0 < i) :
    Head (remainder T i W u) (W.card+j) (u.B*r i+u.A*r (i+1)) := by
  induction d with
  | nil => simp [remainder,Head]
  | @cons W u c d ih =>
    have z := ((g.leading d (i:=i+1) (by omega)).add (nat_head ih.shift c.card)).add
      ((g.leading d hi).scale (display c))
    rw [g.remainder_eq,Multiset.card_cons,show W.card+1+j=W.card+j+1 by omega,
      step,Nat.cast_add,Nat.cast_mul]
    convert z using 1
    ring

structure Low (T : Readout) (j : ℕ) (r : ℕ → Laurent) (t v : Laurent) (a g : Poly)
    extends Stream T j r where
  initial : Head (T 0 0) j t
  reduced : T 1 0=X*a+g
  top : Head a j (r 1)
  lower : Head g j v

variable {t v : Laurent} {a g : Poly}

lemma Low.leading0 (f : Low T j r t v a g) (d : Data W u) :
    Head (T 0 W) (W.card+j) (u.P*t+u.A*r 1) := by
  induction d with
  | nil => simpa using f.initial
  | @cons W u c d ih =>
    rw [f.next,Multiset.card_cons,step,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have q := (form_head c).mul ih
    rw [show 1+(W.card+j)=W.card+j+1 by omega] at q
    rw [show W.card+1+j=W.card+j+1 by omega]
    convert (f.toStream.leading d (i:=1) (by decide)).add q using 1
    ring

end D7.Seat
