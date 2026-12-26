import D7.RowRecObstruction

/-!
# The combined column is nonzero and has degree at most m

All constants below are actual evaluations at zero. Clearing X from
the two divided columns gives an identity without poles.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma undiv (P : Poly) : P.divX*X=P-C (eval 0 P) := by
  rw [←coeff_zero_eq_eval_zero]
  exact eq_sub_of_add_eq (divX_mul_X_add P)

lemma cross_raw {P T U V : Poly} (h : P.divX*T.divX=U.divX*V.divX) :
    (P-C (eval 0 P))*(T-C (eval 0 T))=(U-C (eval 0 U))*(V-C (eval 0 V)) := by
  rw [←undiv,←undiv,←undiv,←undiv]
  linear_combination X^2*h

lemma cross_reduced {P T U V W : Poly} (h : P.divX*T.divX=U.divX*V.divX)
    (eq : P*T=W+U*V) :
    W = C (eval 0 T)*P + C (eval 0 P)*T - C (eval 0 V)*U - C (eval 0 U)*V - C (eval 0 W) := by
  have hz : C (eval 0 P)*C (eval 0 T) = C (eval 0 W) + C (eval 0 U)*C (eval 0 V) := by
    rw [←map_mul,←map_mul,←map_add,←eval_mul,←eval_mul,←eval_add,eq]
  linear_combination cross_raw h - eq - hz

lemma cross_factor {P T U V : Poly} (h : P.divX*T.divX=U.divX*V.divX)
    (eq : P*T=U*V) :
    (C (eval 0 P)*U-C (eval 0 U)*P)*(C (eval 0 P)*V-C (eval 0 V)*P)=0 := by
  have hz : C (eval 0 P)*C (eval 0 T) = C (eval 0 U)*C (eval 0 V) := by
    rw [←map_mul,←map_mul,←eval_mul,←eval_mul,eq]
  linear_combination -C (eval 0 P)*P*(cross_raw h-eq-hz) - P^2*hz - C (eval 0 P)^2*eq

lemma base_at_zero {L : Multiset ℕ} (pos : ∀ p ∈ L, 0<p) : eval 0 (base L)≠0 := by
  simpa using absent_nonzero 0 L (fun h => lt_irrefl _ (pos 0 h))

lemma no_constant_factor {P U : Poly} (hp : eval 0 P ≠ 0) (hu : U.divX≠0)
    (less : U.natDegree < P.natDegree) :
    C (eval 0 P)*U-C (eval 0 U)*P ≠ 0 := by
  intro h
  have h0 : C (eval 0 P)*U=0 := eq_zero_of_dvd_of_natDegree_lt
    (show P ∣ C (eval 0 P)*U by rw [sub_eq_zero.mp h]; exact dvd_mul_left _ _)
    ((natDegree_C_mul_le _ _).trans_lt less)
  have hh := (mul_eq_zero.mp h0).resolve_left (C_eq_zero.not.mpr hp)
  exact hu (by rw [hh,divX_zero])

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

theorem Obstruction.nonzero (e : Obstruction L j l f g c T) :
    column (L+L) (j+l) c ≠ 0 := by
  intro hz
  have h := e.total
  rw [hz,zero_add] at h
  have hp := base_at_zero e.positive
  exact mul_ne_zero
    (no_constant_factor hp e.visibleF (column_strict e.mixed.pos e.start e.left))
    (no_constant_factor hp e.visibleG (column_strict e.mixed.pos (e.start.trans_le e.order) e.right))
    (cross_factor e.cross h)

lemma sub_degree {P Q : Poly} {d : ℕ} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (P-Q).natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hp hq)

theorem Obstruction.bound (e : Obstruction L j l f g c T) :
    (column (L+L) (j+l) c).natDegree ≤ L.card := by
  have hU := (natDegree_column L j f e.left).trans (Nat.sub_le _ _)
  have hV := (natDegree_column L l g e.right).trans (Nat.sub_le _ _)
  have hT : T.natDegree ≤ L.card := by
    by_cases hz : T=0
    · simp [hz]
    have h : (base L*T).natDegree ≤ L.card+L.card := by
      rw [e.total]
      apply natDegree_add_le_of_degree_le
      · have hw := natDegree_column _ _ _ e.both
        rw [Multiset.card_add] at hw
        exact hw.trans (Nat.sub_le _ _)
      · exact natDegree_mul_le.trans (Nat.add_le_add hU hV)
    rw [natDegree_mul (base_monic L).ne_zero hz,base_degree] at h
    omega
  rw [cross_reduced e.cross e.total]
  apply sub_degree _ (by simp)
  apply sub_degree _ ((natDegree_C_mul_le _ _).trans hV)
  apply sub_degree _ ((natDegree_C_mul_le _ _).trans hU)
  exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (base_degree L).le)
    ((natDegree_C_mul_le _ _).trans hT)

end D7.RowRec
