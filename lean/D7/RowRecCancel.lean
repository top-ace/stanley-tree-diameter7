import D7.RowRecObserve

/-!
# Cancellation of the total free term for equal reciprocal sums

The leading terms of the two marked readings cancel because their
ratios A/P agree. The free term lies on the actual line of differences
of layers, so its leading coefficient determines the entire term.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head)
open Seat (responseAt act)
open Trunk (zeroRows leaves)

attribute [local instance] Pole.char0

variable {j : ℕ} {A B : Deck.Bag} {s t : Trunk.Side} {p : Symbol.Poly} {v u : Seat.Stats}

lemma line_head (e : Seat.Line j p) : Head p j (p.coeff j) := by
  obtain ⟨n,hn,X₀,X₁,x,y,_,eq⟩ := e
  have h := ((Symbol.total_head x).sub (Symbol.total_head y)).1
  rw [nsmul_eq_mul,←map_natCast (C : Pole.Laurent →+* Symbol.Poly)] at eq
  rw [←show C (n:Pole.Laurent)*p=FD.total X₀ Symbol.D-FD.total X₁ Symbol.D from eq] at h
  refine ⟨?_,rfl⟩
  by_cases z : p=0
  · simp [z]
  rwa [natDegree_mul (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) z,natDegree_C,zero_add] at h

lemma ratio_identity (a : Seat.Data (zeroRows s) u) (b : Seat.Data (zeroRows t) v)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t))) :
    (v.A:Pole.Laurent)*u.P=(u.A:Pole.Laurent)*v.P := by
  have h : (v.A:ℚ)*u.P=(u.A:ℚ)*v.P := by
    rw [a.ratio (Seat.positive s),b.ratio (Seat.positive t),eq]
    ring
  exact_mod_cast (show v.A*u.P=u.A*v.P by exact_mod_cast h)

lemma bare_G_head (l : leaves s=0) (a : Seat.Data (zeroRows s) u) :
    Head (X*Seat.G s) (zeroRows s).card (u.A*Pole.y 1) := by
  rw [Seat.bare_G l]
  exact a.bare

lemma bare_act_head (l : leaves s=0) (a : Seat.Data (zeroRows s) u)
    (e : Seat.Moment j A B) :
    Head (act s A B) ((zeroRows s).card+j)
      (u.P*responseAt A B 1+u.A*responseAt A B 1) := by
  rw [Seat.bare_act l]
  exact e.low.leading0 a

lemma total_degree (l : leaves s=0) (r : leaves t=0)
    (a : Seat.Data (zeroRows s) u) (b : Seat.Data (zeroRows t) v)
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B)
    (h : Seat.mixedEq s t p A B) :
    u.A*Pole.y 1*(v.A*Pole.y 1)*p.coeff (j+1) +
      v.A*Pole.y 1*(u.P*responseAt A B 1+u.A*responseAt A B 1) -
      u.A*Pole.y 1*(v.P*responseAt A B 1+v.A*responseAt A B 1) = 0 := by
  have ga := bare_G_head l a
  have gb := bare_G_head r b
  have core := (ga.mul gb).mul (line_head line)
  have x := (gb.mul (bare_act_head l a e)).shift
  have y := (ga.mul (bare_act_head r b e)).shift
  rw [show (zeroRows t).card+((zeroRows s).card+j)+1 =
    (zeroRows s).card+(zeroRows t).card+(j+1) by omega] at x
  rw [show (zeroRows s).card+((zeroRows t).card+j)+1 =
    (zeroRows s).card+(zeroRows t).card+(j+1) by omega] at y
  apply Seat.Head_vanish ((core.add x).sub y)
  unfold Seat.mixedEq at h
  linear_combination (X:Symbol.Poly)^2 * h

theorem equal_line (l : leaves s=0) (r : leaves t=0)
    (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (eq : weight (profile (zeroRows s))=weight (profile (zeroRows t)))
    (line : Seat.Line (j+1) p) (e : Seat.Moment j A B)
    (h : Seat.mixedEq s t p A B) : p=0 := by
  obtain ⟨u,a⟩ := Seat.data_exists (zeroRows s)
  obtain ⟨v,b⟩ := Seat.data_exists (zeroRows t)
  have pos := e.pos
  apply line.unique (by omega)
  have na : (u.A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (a.a_pos (Seat.positive s) hs).ne'
  have nb : (v.A:Pole.Laurent)≠0 := Nat.cast_ne_zero.mpr (b.a_pos (Seat.positive t) ht).ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero na (Seat.y_ne 1)) (mul_ne_zero nb (Seat.y_ne 1)))
  rw [mul_zero]
  linear_combination total_degree l r a b line e h -
    Pole.y 1 * responseAt A B 1 * ratio_identity a b eq

end D7.RowRec
