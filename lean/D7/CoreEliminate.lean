import D7.CoreProfile

/-! # Removing the free term by the incidence-kernel theorem -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def combination (x y : Profile) (p : Poly) (A B : Bag) :=
  (x.den:Poly)*((y.den:Poly)*p)+(y.den:Poly)*offset x A B-(x.den:Poly)*offset y A B

def difference (x y : Profile) (s t : Side) (A B : Bag) :=
  (y.den:Poly)*(rest x s A B*station y t)-(x.den:Poly)*(station x s*rest y t A B)

variable {j n : ℕ} {s t : Side} {x y : Profile} {A B : Bag} {p q r : Poly}

lemma equation_split (e : mixedEq s t p A B) (x y : Profile) :
    station x s*station y t*combination x y p A B+difference x y s t A B=0 := by
  rw [combination,difference,rest,rest,station,station,offset,offset]
  rw [mixedEq] at e
  linear_combination x.factor*y.factor*x.den*y.den*e

lemma Fits.leading_diff (l : Fits j s A B x) (b : Fits j t A B y) :
    Head (difference x y s t A B) ((zeroRows s).card+(zeroRows t).card+j)
      (y.den*(x.result*y.mass)-x.den*(x.mass*y.result)) := by
  have f := nat_head (l.low.mul b.top) y.den
  have g := nat_head (l.top.mul b.low) x.den
  rw [add_right_comm (zeroRows s).card] at f
  rw [←Nat.add_assoc] at g
  exact f.sub g

lemma reduce_free (k : Line (j+1) p) (hj : 0<j) {v : Laurent} (nz : v≠0)
    (h : Head q n v) (lo : r.natDegree ≤ n+j) (e : q*p+r=0) : r=0 := by
  have zero : p.coeff (j+1)=0 := by
    by_contra bad
    have a := le_natDegree_of_ne_zero bad
    have b := le_natDegree_of_ne_zero (h.2.trans_ne nz)
    have nq : q≠0 := by intro he; exact nz (h.2.symm.trans (by rw [he,coeff_zero]))
    have np : p≠0 := by intro he;exact bad (by rw [he,coeff_zero])
    have w := congrArg natDegree (eq_neg_of_add_eq_zero_left e)
    rw [natDegree_mul nq np,natDegree_neg] at w
    omega
  rw [k.unique (by omega) zero,mul_zero,zero_add] at e
  exact e

structure Relation (j : ℕ) (s t : Side) (p : Poly) (A B : Bag) extends Moment j A B where
  nonzero : A≠B
  mixed : mixedEq s t p A B
  free : Line (j+1) p
  shifts : ∀ i, 0 < i → Line (j+1) (normShift i A B)

theorem Relation.eliminate (e : Relation j s t p A B)
    (l : Fits j s A B x) (b : Fits j t A B y) :
    (y.den:Laurent)*(x.result*y.mass)=(x.den:Laurent)*(x.mass*y.result) := by
  have d := l.leading_diff b
  have k : Line (j+1) (combination x y p A B) :=
    (((e.free.nat y.den).nat x.den).add (((e.shifts _ l.pos).nat x.num).nat y.den)).sub
      (((e.shifts _ b.pos).nat y.num).nat x.den)
  exact sub_eq_zero.mp (Head_vanish d
    (reduce_free k e.pos (mul_ne_zero l.nz b.nz) (l.top.mul b.top) d.1 (equation_split e.mixed x y)))

lemma make_relation {u v : Side} (m : Match s t u v) (a : Seat.Fixed s u) (b : Seat.Fixed t v)
    (r : Ready s) (q : Ready t) (data : Good (all s t) (all u v))
    (e : First j (bright s) (bright u)) (f : Below j (bright t) (bright v))
    (g : Good (bright s) (bright u)) :
    Relation j s t (coeffFree (j+1) s t u v) (slice j (bright s)) (slice j (bright u)) := by
  have hj : 0<j := by
    by_contra! h
    exact e.2 (g.low _ (by omega))
  obtain ⟨x,y⟩ := first_mixed m a b r q data e.1 f
  exact ⟨⟨slice_layer (allowed s) j,slice_layer (allowed u) j,hj⟩,
    e.2,y,x,fun _ hi => norm_line (allowed s) (allowed u) g hj hi⟩

end D7.Seat
