import D7.PairIdentity

/-! # Allocation and total-table contributions under one common core -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

variable {s t u v : Side} {j l k n : ℕ} {a c : Dual} {r : Poly}

lemma Common.cross_at (q : Common s t u v) (d : At n (together s t-together u v) c)
    (m : At n (splitChange s u v) a) (b : At n (splitImpact s u v) r) :
    At n (cross s t-cross u v) (G s*Hub.psi model.y (start s*(c+a))-r) := by
  have x := ((q.closed_sum d m).left (shutSide s)).sub b
  rw [shut_const,splitImpact,show
    shutSide s*(shutSide s+shutSide t-shutSide u-shutSide v)-
      (shutSide s-shutSide u)*(shutSide s-shutSide v)=
      shutSide s*shutSide t-shutSide u*shutSide v by ring] at x
  have g := d.left ((core model s)^2)
  rw [←q.open_pair] at g
  have e := ((g.left (edge model)).shut model.u model.y).weaken
  rw [mul_sub,←mul_assoc,←mul_assoc,map_sub,mul_sub] at e
  have z := x.add e
  rw [add_zero,sub_add_sub_comm] at z
  exact z

lemma split_at (e : Below j (bright s) (bright u)) (f : Below l (bright s) (bright v)) :
    At (j+1+(l+1)) (splitChange s u v) (change j s u*change l s v) :=
  (joined_at e).mul (joined_at f)

lemma Common.impact_at (q : Common s t u v) (e : Below j (bright s) (bright u))
    (f : Below l (bright s) (bright v)) :
    At (j+1+(l+1)) (splitImpact s u v) (impact j s u*impact l s v) :=
  (closed q.left' e).mul (closed q.right' f)

lemma At_to_le {R : Type} [CommRing R] {p : R⟦X⟧} {a : R} (e : At k p a) (h : n≤k) :
    ∃ b, At n p b := by
  rcases lt_or_eq_of_le h with d|rfl
  · exact ⟨_,e.lower d⟩
  exact ⟨_,e⟩

lemma Common.empty_cross (q : Common s t u v) (h : Isolated s)
    (e : Below j (bright s) (bright u)) (f : Below l (bright s) (bright v))
    (d : Below k (all s t) (all u v)) (u1 : n≤k+1) (u2 : n≤j+1+(l+1)) :
    At n (cross s t-cross u v)
      (if n=j+1+(l+1) then -(impact j s u*impact l s v) else 0) := by
  obtain ⟨c,w⟩ := At_to_le (together_at d) u1
  rcases lt_or_eq_of_le u2 with m|rfl
  · simpa only [shut_iso h,zero_mul,sub_zero,ite_eq_right m.ne] using
      q.cross_at w ((split_at e f).lower m) ((q.impact_at e f).lower m)
  simpa only [shut_iso h,zero_mul,zero_sub,ite_true] using
    q.cross_at w (split_at e f) (q.impact_at e f)

lemma gain_empty {t : Side} (s : Side) (h : Isolated t) :
    gain s t=Polynomial.C (Pole.y 1) := by
  rw [gain,shut_iso h,mul_zero,zero_add,E,start_zero h.1,h.2,ask_empty _ (by decide)]

lemma Common.isolated_right (q : Common s t u v) (h : Isolated s) : Isolated t :=
  ⟨q.right.1.symm.trans h.1,q.right.2.symm.trans h.2⟩

end D7.Seat
