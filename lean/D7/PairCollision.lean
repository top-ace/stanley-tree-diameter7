import D7.PairEmpty

/-! # The only possible collision of orders with two empty zero centres -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def coeffFree (k : ℕ) (s t u v : Side) := coeff k (freePart s t-freePart u v)
def Test (k j : ℕ) (s u : Side) :=
  Below j (bright s) (bright u) ∧ (k<j ∨ slice j (bright s)≠slice j (bright u))

lemma test_exists (k : ℕ) (s u : Side) : ∃ j, Test k j s u := by
  by_cases e : bright s=bright u
  · exact ⟨k+1,fun _ _ => by rw [e],.inl (Nat.lt_succ_self _)⟩
  obtain ⟨j,p,d⟩ := first_exists e
  exact ⟨j,p,.inr d⟩

variable {s t u v : Side} {j k l : ℕ}

lemma Test.first (e : Test k j s u) (h : j≤k) : First j (bright s) (bright u) :=
  ⟨e.1,e.2.resolve_left (not_lt.mpr h)⟩

lemma coeff_ne (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v)) :
    (coeffFree k s t u v).coeff k≠0 :=
  (first_nonzero (allowed_add (allowed s) (allowed t)) (allowed_add (allowed u) (allowed v)) g d).2

lemma Common.leading_empty (q : Common s t u v) (h : Isolated s)
    (d : Below k (all s t) (all u v)) :
    At (k+1) ((freePart s t-freePart u v)*cross s t)
      (coeffFree k s t u v*Polynomial.C (Pole.y 1)) := by
  have x := (free_change d).mul (first_cross t h)
  rw [gain_empty s (q.isolated_right h)] at x
  exact x

theorem Common.collision (q : Common s t u v) (m : Match s t u v) (h : Isolated s)
    (g : Good (all s t) (all u v)) (d : First k (all s t) (all u v))
    (e : Test k j s u) (f : Test k l s v) :
    k=j+l+1 ∧ coeffFree k s t u v*Polynomial.C (Pole.y 1)=impact j s u*impact l s v := by
  have a := q.leading_empty h d.1
  rcases lt_or_ge (j+1+(l+1)) (k+1) with early|late
  · have b := q.empty_cross h e.1 f.1 d.1 early.le le_rfl
    rw [ite_eq_left rfl] at b
    have z := ((a.lower early).add (b.left (freePart u v))).vanish (value_zero m)
    rw [free_const,one_mul,zero_add,neg_eq_zero] at z
    exact (mul_ne_zero (impact_ne h q.left' (e.first (by omega)))
      (impact_ne h q.right' (f.first (by omega))) z).elim
  have b := q.empty_cross h e.1 f.1 d.1 le_rfl late
  have z := (a.add (b.left (freePart u v))).vanish (value_zero m)
  rw [free_const,one_mul] at z
  rcases lt_or_eq_of_le late with early|same
  · rw [ite_eq_right early.ne,add_zero] at z
    have n := (mul_eq_zero.mp z).resolve_right (Polynomial.C_ne_zero.mpr (y_ne _))
    exact (coeff_ne g d (by rw [n,Polynomial.coeff_zero])).elim
  rw [ite_eq_left same,←sub_eq_add_neg,sub_eq_zero] at z
  exact ⟨by omega,z⟩

end D7.Seat
