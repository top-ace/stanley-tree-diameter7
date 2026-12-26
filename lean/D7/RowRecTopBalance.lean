import D7.RowRecTopRead

/-!
# The common leading coefficient for two equal profiles

The two quadratic numerators first give the pooled moment. Faithfulness
recovers the whole pooled tensor from that coefficient. Substitution
back into the polynomial identity now gives a product of two differences.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

attribute [local instance] laurent_char

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {A B U V : Side} {S : Finset ℕ} {p n : ℕ}

lemma contraction_add (D : ℕ → ℕ → R) (A B : Side) (S : Finset ℕ) (z : ℕ → R) (n : ℕ) :
    contraction D (A+B) S z n=contraction D A S z n+contraction D B S z n := by
  simp only [contraction,mask,mass,Multiset.map_add,Multiset.sum_add,mul_add,
    Finset.sum_add_distrib]

lemma diff_add (P : UnitsAt R) (r : R) :
    diffMatrix P r S (A+B) (U+V) n=diffMatrix P r S A U n+diffMatrix P r S B V n := by
  rw [diffMatrix,diffMatrix,diffMatrix,contraction_add,contraction_add]
  abel

lemma TopAgreement.zero (h : TopAgreement A U S n) (a : Covers A S) (u : Covers U S)
    (P : UnitsAt R) (r : R) : diffMatrix P r S A U n=0 := by
  have left (i j : ℕ) (hi : i<2) : matrix (dial P 0 r) i j=0 := by
    rw [matrix_value,denom_low _ _ hi,zero_mul,zero_mul]
  have right (i j : ℕ) (hj : j<2) : matrix (dial P 0 r) i j=0 := by
    rw [matrix_value,denom_low _ _ hj,mul_zero,zero_mul]
  rw [diffMatrix,sub_eq_zero,contraction_words _ _ (ratios_low _) left right a,
    contraction_words _ _ (ratios_low _) left right u]
  apply Finset.sum_congr rfl
  intro t _
  rw [h _ (word_card t) (word_mem t)]

lemma matrix_balance [IsDomain R] [CharZero R] (P : UnitsAt R) (r : R)
    (sa : rowsOf p A) (sb : rowsOf p B) (su : rowsOf p U) (sv : rowsOf p V)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (ca : A.card=n+2) (cb : B.card=n+2) (cu : U.card=n+2) (cv : V.card=n+2)
    (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (e : correctionTerm P r A*divisor P r B+divisor P r A*correctionTerm P r B=
      correctionTerm P r U*divisor P r V+divisor P r U*correctionTerm P r V) :
    diffMatrix P r S A U n*divisor P r B+diffMatrix P r S B V n*divisor P r A=0 := by
  rw [←divisor_eq P r eq.1,←divisor_eq P r eq.2] at e
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero (α:=R))))
  rw [mul_zero,mul_add,←mul_assoc,←matrix_difference P r sa su a u ca cu eq.1,
    ←mul_assoc _ (diffMatrix P r S B V n),←matrix_difference P r sb sv b v cb cv eq.2]
  linear_combination 2 * e

abbrev readout (W : Side) := divisor laurentPoint.up X W

abbrev gap (W U : Side) (S : Finset ℕ) (n : ℕ) :=
  diffMatrix laurentPoint.up X S W U n

theorem pooled_top (sa : rowsOf p A) (sb : rowsOf p B) (hp : 0<p)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (ca : A.card=n+2) (cb : B.card=n+2)
    (e : gap A U S n*readout B+gap B V S n*readout A=0) :
    TopAgreement (A+B) (U+V) S n := by
  have h := congrArg (fun Q : Laurent[X] => Q.coeff (2+(n+1))) e
  unfold gap readout at h
  rw [coeff_add,coeff_mul_add_eq_of_natDegree_le (diff_low _ _ _ _ _) (divisor_bound _ sb cb),
    coeff_mul_add_eq_of_natDegree_le (diff_low _ _ _ _ _) (divisor_bound _ sa ca),
    divisor_top _ sb cb,divisor_top _ sa ca,coeff_zero,←add_mul] at h
  have f := (mul_eq_zero.mp h).resolve_right (divisor_top_ne p n hp)
  rw [←coeff_add,←diff_add,diff_lead,sub_eq_zero] at f
  exact leading_injective (a.add b) (u.add v) f

lemma gap_recovers (a : Covers A S) (u : Covers U S) (sa : rowsOf p A) (su : rowsOf p U)
    (va : valid A) (vu : valid U) (ca : A.card=n+2) (cu : U.card=n+2)
    (eq : G labels A=G labels U) (e : gap A U S n=0) : A=U := by
  have h := congrArg (fun Q : Laurent[X] => Q.coeff 2) e
  rw [gap,diff_lead,coeff_zero,sub_eq_zero] at h
  exact (leading_injective a u h).recover a u sa su va vu ca cu eq

theorem split_balance (sa : rowsOf p A) (sb : rowsOf p B) (su : rowsOf p U) (sv : rowsOf p V)
    (a : Covers A S) (b : Covers B S) (u : Covers U S) (v : Covers V S)
    (va : valid A) (vb : valid B) (vu : valid U) (vv : valid V)
    (ca : A.card=n+2) (cb : B.card=n+2) (cu : U.card=n+2) (cv : V.card=n+2)
    (eq : G labels A=G labels U ∧ G labels B=G labels V)
    (h : TopAgreement (A+B) (U+V) S n)
    (e : gap A U S n*readout B+gap B V S n*readout A=0) :
    A=U ∧ B=V ∨ readout A=readout B := by
  have he := h.zero (a.add b) (u.add v) laurentPoint.up X
  rw [diff_add] at he
  change gap A U S n + gap B V S n = 0 at he
  have hf : gap A U S n*(readout A-readout B)=0 := by
    linear_combination readout A * he - e
  rcases mul_eq_zero.mp hf with left|right
  · rw [left,zero_add] at he
    exact Or.inl ⟨gap_recovers a u sa su va vu ca cu eq.1 left,
      gap_recovers b v sb sv vb vv cb cv eq.2 he⟩
  · exact Or.inr (sub_eq_zero.mp right)

end D7.RowRec
