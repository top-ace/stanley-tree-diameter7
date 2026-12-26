import D7.RowRecStarProject

/-!
# Newton's relation over the polynomial coefficient ring

Specializing the inner variable at every rational value transfers
the elementary relation already proved over the rationals.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def outerElementary (L : Multiset Poly) : Bi :=
  (L.map fun a => 1+C a*X).prod

def outerMoment (L : Multiset Poly) (j : ℕ) : Poly := (L.map fun p => p^j).sum

lemma outer_at (L : Multiset Poly) (r : ℚ) :
    (outerElementary L).map (evalRingHom r)=elementary (L.map (evalRingHom r)) := by
  induction L using Multiset.induction_on with
  | empty => simp [outerElementary,elementary]
  | cons a L ih =>
    rw [outerElementary,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,←outerElementary,
      ih,Multiset.map_cons,elementary_cons,Polynomial.map_add,Polynomial.map_one,
      Polynomial.map_mul,map_C,map_X]

lemma outer_value (L : Multiset Poly) (j : ℕ) (r : ℚ) :
    eval r ((outerElementary L).coeff j)=(elementary (L.map (evalRingHom r))).coeff j := by
  rw [←outer_at,coeff_map]
  rfl

lemma outer_power (L : Multiset Poly) (j : ℕ) (r : ℚ) :
    eval r (outerMoment L j)=moment (L.map (evalRingHom r)) j := by
  change evalRingHom r _=_
  simp [outerMoment,moment,Multiset.map_map,map_multiset_sum]

lemma outer_newton (L : Multiset Poly) (n : ℕ) :
    (outerElementary L).coeff (n+1)*C ((n:ℚ)+1) =
    ∑ i∈Finset.range (n+1), C ((-1:ℚ)^i)*outerMoment L (i+1)*(outerElementary L).coeff (n-i) := by
  apply Polynomial.funext
  intro r
  rw [eval_mul,outer_value,eval_C,newton,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_mul,eval_C,outer_value,outer_power]

lemma outer_zero (L : Multiset Poly) : (outerElementary L).coeff 0=1 := by
  apply Polynomial.funext
  intro r
  rw [outer_value,elementary_zero,eval_one]

lemma outer_last (L : Multiset Poly) : (outerElementary L).coeff L.card=L.prod := by
  induction L using Multiset.induction_on with
  | empty => simp [outerElementary]
  | cons a L ih =>
    have d : (outerElementary L).coeff (L.card+1)=0 := by
      apply Polynomial.funext
      intro r
      rw [outer_value,eval_zero]
      apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt (elementary_bound _)
      rw [Multiset.card_map];omega
    rw [outerElementary,Multiset.map_cons,Multiset.prod_cons,←outerElementary,
      Multiset.card_cons,add_mul,one_mul,coeff_add,d,zero_add,mul_assoc,coeff_C_mul,coeff_X_mul,
      ih,Multiset.prod_cons]

lemma star_congr_product {D P Q R S : Poly} (h : D ∣ P-Q) (k : D ∣ R-S) :
    D ∣ P*R-Q*S := by
  rw [show P*R-Q*S=(P-Q)*R+Q*(R-S) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right k _)

lemma outer_congr {D : Poly} {L M : Multiset Poly}
    (h : ∀ j, D ∣ outerMoment L j-outerMoment M j) (n : ℕ) :
    D ∣ (outerElementary L).coeff n-(outerElementary M).coeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [outer_zero,outer_zero,sub_self];exact dvd_zero _
    | succ n =>
      have u : IsUnit (C ((n:ℚ)+1) : Poly) := (isUnit_iff_ne_zero.mpr
        (show (n:ℚ)+1≠0 by positivity)).map C
      apply u.dvd_mul_right.mp
      rw [sub_mul,outer_newton,outer_newton,←Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro i _
      exact star_congr_product (by rw [←mul_sub];exact dvd_mul_of_dvd_right (h _) _)
        (ih _ (by omega))

lemma outer_product_congr {D : Poly} {L M : Multiset Poly} (e : L.card=M.card)
    (h : ∀ j, D ∣ outerMoment L j-outerMoment M j) : D ∣ L.prod-M.prod := by
  have a := outer_congr h L.card
  rw [outer_last,e,outer_last] at a
  exact a

end D7.RowRec
