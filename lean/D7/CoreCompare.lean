import D7.CoreLit

/-! # The first possible mixed difference, with both sides retained -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Deck Pole Symbol Ordered

def act (s : Side) (A B : Bag) := Hub.psi model.y (start s*signal A B)
def mixedEq (s t : Side) (p : Poly) (A B : Bag) :=
  G s*G t*p+G t*act s A B-G s*act t A B=0

variable {s t u v : Side} {A B : Bag} {j : ℕ}

lemma balanced {U V : Bag} (eq : A+U=B+V) : signal U V= -signal A B := by
  have k := congrArg (fun S => FD.total S (Machine.marked model)) eq
  simp only [FD.total_add] at k
  rw [signal,signal,FD.delta,FD.delta]
  linear_combination k

lemma bare_act (a : leaves s=0) (A B : Bag) : act s A B=hit A B 0 (zeroRows s) := by
  rw [act,start_zero a,hit,ask_zero]

lemma lit_act (a : leaves t≠0) (A B : Bag) :
    act t A B=C (b (leaves t))*hit A B (leaves t) (zeroRows t) := by
  rw [act,start_eq,Hub.rate,ite_eq_right a,hit,ask,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  change C (C (b (leaves t))) * _ * _ * _=_
  ring

lemma bare_G (a : leaves s=0) : G s=ask 0 (H (zeroRows s)) := by rw [G,start_zero a,ask_zero]

lemma lit_G (a : leaves t≠0) :
    G t=C (b (leaves t))*ask (leaves t) (H (zeroRows t)) := by
  rw [G,←ask_zero,lit_ask a,add_zero]

lemma bare_rest (a : leaves s=0) (u : Stats) (A B : Bag) :
    bareRest (zeroRows s) u A B=u.A*act s A B-u.sum*G s*normShift 1 A B := by
  rw [bareRest,bare_act a,bare_G a]

lemma lit_rest (a : leaves t≠0) (A B : Bag) :
    litRest (leaves t) (zeroRows t) A B=act t A B-G t*normShift (leaves t) A B := by
  rw [litRest,lit_act a,lit_G a,mul_sub,mul_assoc]

lemma first_mixed (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    Line (j+1) (coeffFree (j+1) s t u v) ∧
    mixedEq s t (coeffFree (j+1) s t u v) (slice j (bright s)) (slice j (bright u)) := by
  have h := first_regular m a b r q data e f
  have d := below_more (below_add e f) h
  refine ⟨free_line d (by omega) data,?_⟩
  rw [all,all,Deck.plus,Deck.plus] at h
  have z := (((free_change d).right (cross s t)).add
    ((compared a b e f).left (freePart u v))).vanish (value_zero m)
  have g : impact j t v= -act t (slice j (bright s)) (slice j (bright u)) := by
    change Hub.psi model.y (start t*signal _ _)=_
    rw [balanced h,mul_neg,map_neg];rfl
  rw [cross_const,free_const,one_mul,g] at z
  rw [mixedEq,coeffFree]
  change _+G t*impact j s u-_=_
  linear_combination z

end D7.Seat
