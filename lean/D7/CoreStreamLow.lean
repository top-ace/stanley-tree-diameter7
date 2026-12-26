import D7.CoreStream

/-! # The second coefficient when the unshifted term has a degree drop -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole

def correction (T : Readout) (a : Poly) (W : RowRec.Side) (u : Stats) :=
  X*(T 0 W-X^W.card*((u.P:Poly)*T 0 0+(u.A:Poly)*a))

variable {W : RowRec.Side} {u : Stats} {j : ℕ} {r : ℕ → Laurent} {T : Readout}
  {t v : Laurent} {a g : Poly}

lemma Low.correction_eq (f : Low T j r t v a g) (u : Stats) (W : RowRec.Side) (c : Row) :
    correction T a (c ::ₘ W) (step c u) =
      X*(remainder T 1 W u+X^W.card*((u.P:Poly)*g)+C (display c)*T 0 W+
        (c.card:Poly)*correction T a W u) := by
  rw [correction,f.next,form_eq,step,Multiset.card_cons,Nat.cast_mul,Nat.cast_add,
    Nat.cast_mul,pow_succ,remainder,correction,f.reduced]
  ring

lemma Low.second0 (f : Low T j r t v a g) (d : Data W u) :
    Head (correction T a W u) (W.card+j) (u.B*t+u.F*r 1+u.A*v+u.D*r 2) := by
  induction d with
  | nil => simp [correction,Head]
  | @cons W u c d ih =>
    have m := simple_degree _ _ _ (nat_head f.lower u.P) W.card
    have z := ((((f.toStream.second d (i:=1) (by decide)).add m).add
      ((f.leading0 d).scale (display c))).add (nat_head ih c.card)).shift
    rw [f.correction_eq,Multiset.card_cons,show W.card+1+j=W.card+j+1 by omega,step]
    push_cast
    convert z using 1
    ring

lemma head_drop {p : Poly} {n : ℕ} {u : Laurent} (h : Head (X*p) (n+1) u) :
    Head p n u := by
  refine ⟨?_,by simpa [coeff_X_mul] using h.2⟩
  by_cases hp : p=0
  · simp [hp]
  have g := h.1
  rw [natDegree_mul X_ne_zero hp,natDegree_X] at g
  omega

lemma head_zero (k : ℕ) : Head 0 k 0 := by simp [Head]

lemma Head_vanish {p : Poly} {n : ℕ} {u : Laurent} (h : Head p n u) (z : p=0) :
    u=0 := h.2.symm.trans (by rw [z,coeff_zero])

end D7.Seat
