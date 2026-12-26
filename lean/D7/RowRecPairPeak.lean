import D7.RowRecPairZero

/-!
# The coefficient that detects an allocation change

In the second factor a positive layer has no unshifted response.
For the zeroth layer the extra term is exactly the one removed by
the padded comparison.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head ask model)
open Seat (signal responseAt)
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer)

attribute [local instance] Pole.char0

variable {A B U V : Bag} {j l m p : ℕ}

def secondPeak (m p : ℕ) (A B U V : Bag) :=
  m*Pole.y 1*(p*twoMarks A B U V)-
    (p*responseAt A B 1+m*responseAt A B 1)*(p*responseAt U V 0)

lemma secondPeak_ne (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V)
    (left : A≠B) (right : U≠V) (hm : 0<m) (hp : 0<p) :
    secondPeak m p A B U V≠0 := by
  have mne : (m:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have pne : (p:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rcases eq_zero_or_pos l with rfl|pos
  · have h := twoMarks_ne a b (padded_regular m p U V u) (padded_regular m p V U v) left
      (fun eq => right (padded_injective hm hp eq))
    have k := mul_ne_zero (mul_ne_zero pne (Seat.y_ne 1)) h
    rw [padded_sum m p u v] at k
    intro e
    apply k
    unfold secondPeak at e
    linear_combination e - (p:Pole.Laurent)*(p+m:Pole.Laurent)*responseAt U V 0*
      responseAt A B 1 * Pole.yb 1
  have z : responseAt U V 0=0 := by
    rw [responseAt,FD.delta,unshifted_positive u pos,unshifted_positive v pos,sub_self]
  rw [secondPeak,z,mul_zero,mul_zero,sub_zero]
  exact mul_ne_zero (mul_ne_zero mne (Seat.y_ne 1)) (mul_ne_zero pne (twoMarks_ne a b u v left right))

def picked (a : Tag) := Machine.marked model a.1 a.2

def jointSignal (d : ℕ) (a b : Tag) := ask d (picked a*picked b)

lemma joint_formula (d : ℕ) (a b : Tag) :
    jointSignal d a b=pairQ (d+2) a.1 b.1 a.2 b.2 +
      X*pairQ (d+1) a.1 b.1 a.2 b.2 + X*pairQ (d+1) a.1 b.1 a.2 b.2 +
      X*(X*pairQ d a.1 b.1 a.2 b.2) := by
  simp only [jointSignal,picked,pairQ,Symbol.marked_eq,ask]
  rw [←Hub.scalar,←Hub.scalar,←Hub.scalar,←map_add,←map_add,←map_add]
  apply congrArg (Hub.psi model.y)
  simp only [pow_add,pow_one]
  ring

lemma joint_head (d : ℕ) (a b : Tag) (x : Pole.Regular j a) (y : Pole.Regular l b) :
    Head (jointSignal d a b) (j+1+(l+1)) (pairR d a.1 b.1 a.2 b.2) := by
  have h (k : ℕ) := (pair_recurrence k _ _ x.1 y.1 a.2 b.2).1
  have f := (h (d+1)).shift.next
  rw [joint_formula,←x.2.2,←y.2.2,show a.2.card+1+(b.2.card+1)=a.2.card+b.2.card+1+1 by omega]
  simpa only [zero_add] using ((((h (d+2)).next.next.add f).add f).add (h d).shift.shift)

lemma tag_head {n : ℕ} {f : Tag → Symbol.Poly} {g : Tag → Pole.Laurent}
    (a : Layer j A) (b : Layer j B) (h : ∀ x, Pole.Regular j x → Head (f x) n (g x)) :
    Head (tagDiff A B f) n (tagDiff A B g) :=
  (Symbol.head_sum n (S:=A) (f:=f) (g:=g) (fun x hx => h x (a x hx))).sub
    (Symbol.head_sum n (S:=B) (f:=f) (g:=g) (fun x hx => h x (b x hx)))

lemma ask_distributed (d : ℕ) (A B : Bag) (q : Symbol.Dual) :
    ask d (signal A B*q)=tagDiff A B (fun a => ask d (picked a*q)) := by
  have e : signal A B=tagDiff A B picked := rfl
  rw [e,ask,tagDiff,tagDiff,sub_mul,mul_sub,map_sub,←Multiset.sum_map_mul_right,
    ←Multiset.sum_map_mul_right,←Multiset.sum_map_mul_left,←Multiset.sum_map_mul_left,
    map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  rfl

lemma ask_joint (d : ℕ) (A B U V : Bag) :
    ask d (signal A B*signal U V)=tagDiff A B (fun a => tagDiff U V (jointSignal d a)) := by
  rw [ask_distributed]
  apply congrArg (tagDiff A B)
  funext a
  rw [mul_comm,ask_distributed]
  apply congrArg (tagDiff U V)
  funext b
  rw [mul_comm]
  rfl

lemma signal_heads (a : Layer j A) (b : Layer j B) (u : Layer l U) (v : Layer l V) (d : ℕ) :
    Head (ask d (signal A B*signal U V)) (j+1+(l+1))
      (tagDiff A B fun x => tagDiff U V fun y => pairR d x.1 y.1 x.2 y.2) := by
  rw [ask_joint]
  exact tag_head a b fun x hx => tag_head u v fun y hy => joint_head d x y hx hy

end D7.RowRec
