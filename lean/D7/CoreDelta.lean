import D7.CoreFirst

/-! # First-order comparison at fixed core rows -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def Fixed (s u : Side) := leaves s=leaves u ∧ zeroRows s=zeroRows u
def change (j : ℕ) (s u : Side) :=
  FD.delta (slice j (bright s)) (slice j (bright u)) (marked model)
def impact (j : ℕ) (s u : Side) := Hub.psi model.y (start s*change j s u)

variable {s t u v : Side} {j : ℕ}

lemma Fixed.core (e : Fixed s u) : Machine.core model s=Machine.core model u := by
  rw [Machine.core,Machine.core,e.1,e.2]

lemma Fixed.initial (e : Fixed s u) : start s=start u := congrArg constantCoeff e.core
lemma Fixed.known (e : Fixed s u) : G s=G u := congrArg (Hub.psi model.y) e.initial

lemma opened (a : Fixed s u) (e : Below j (bright s) (bright u)) :
    At (j+1) (opening s-opening u) (start s*change j s u) := by
  let _ := Pole.char0
  have k := bound_first model e
  have b : At (j+1) (bound model (bright s)-bound model (bright u)) (change j s u) := ⟨k.1,k.2⟩
  rw [opening,opening,half,half,←a.core,←mul_sub]
  exact b.left _

lemma closed (a : Fixed s u) (e : Below j (bright s) (bright u)) :
    At (j+1) (shutSide s-shutSide u) (impact j s u) := by
  rw [shutSide,shutSide,←map_sub]
  exact (opened a e).shut _ _

lemma compared (a : Fixed s u) (b : Fixed t v)
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    At (j+1) (cross s t-cross u v) (impact j s u*G t+G s*impact j t v) := by
  have cut := paired (closed a e) (closed b f)
  rw [shut_const,shut_const,←a.known] at cut
  have edgeStep := ((paired (opened a e) (opened b f)).left (edge model)).shut model.u model.y
  have k := cut.add edgeStep.weaken
  rw [add_zero,mul_sub (edge model),map_sub,mul_sub X,sub_add_sub_comm,
    ←mul_assoc (edge model),←mul_assoc (edge model)] at k
  exact k

lemma below_add (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    Below j (all s t) (all u v) := by
  intro i hi
  rw [all,all,Deck.plus,Deck.plus,e _ hi,f _ hi]

lemma free_change (e : Below j (all s t) (all u v)) :
    At j (freePart s t-freePart u v) (coeff j (freePart s t-freePart u v)) := by
  let _ := Pole.char0
  exact ⟨(free_first model e).1,rfl⟩

lemma value_zero (m : Match s t u v) :
    (freePart s t-freePart u v)*cross s t+freePart u v*(cross s t-cross u v)=0 := by
  linear_combination exact_value m

lemma first_isolated (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (h : Isolated s) (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    coeff j (freePart s t-freePart u v)*gain s t+
      Hub.psi model.y (change j s u)*G t=0 := by
  have x := ((free_change (below_add e f)).mul (first_cross t h)).add
    ((compared a b e f).left (freePart u v))
  rw [free_const,one_mul,shut_iso h,zero_mul,add_zero,impact,start_isolated h,one_mul] at x
  exact x.vanish (value_zero m)

lemma first_regular (m : Match s t u v) (a : Fixed s u) (b : Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : Below j (bright s) (bright u)) (f : Below j (bright t) (bright v)) :
    slice j (all s t)=slice j (all u v) := by
    by_contra ne
    have x := ((free_change (below_add e f)).right (cross s t)).add
      (((compared a b e f).lower (Nat.lt_succ_self _)).left (freePart u v))
    rw [mul_zero,add_zero,cross_const] at x
    have z := (mul_eq_zero.mp (x.vanish (value_zero m))).resolve_right
      (mul_ne_zero (G_ne r) (G_ne q))
    have u1 := (first_nonzero (allowed_add (allowed s) (allowed t))
      (allowed_add (allowed u) (allowed v)) data ⟨below_add e f,ne⟩).2
    exact u1 (by
      change (coeff j (freePart s t-freePart u v)).coeff j=0
      rw [z,Polynomial.coeff_zero])

end D7.Seat
