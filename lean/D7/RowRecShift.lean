import D7.RowRecSwing

/-!
# Removing the common translation

All rows in this calculation have exactly p entries. The term of order
m-2 carries two independent labels. Lower powers and the diagonal
(single-occurrence) correction cancel before any division is used.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] {W U : Side} {p n : ℕ} {S : Finset ℕ}

lemma form_shift (z : ℕ → R) (r : R) (c : Row) :
    form (fun i => z i-r) c = form z c - c.card*r := by
  rw [form,Multiset.sum_map_sub,←form,←form,form_const]

lemma response_shift (F : Frame R) (z : ℕ → R) (r : R) (sw : rowsOf p W) (n : ℕ) :
    response F W (fun i => z i-r) n = response F W z n +
      ∑ k∈Finset.range n, ((-(p*r))^(n-k)*(n.choose k : R))*response F W z k := by
  unfold response
  simp only [←mass_scale]
  rw [←mass_sum,←mass_add]
  apply mass_congr
  intro c hc
  rw [form_shift,sw c hc,sub_eq_add_neg,add_pow,Finset.sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,mul_add,add_comm,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [IsDomain R] [CharZero R] [Algebra ℚ R]

lemma response_diff (F : Frame R) (z : ℕ → R) (r : R)
    (sw : rowsOf p W) (su : rowsOf p U) (hw : Covers W S) (hu : Covers U S)
    (agree : Agree W U (n+2)) :
    response F W (fun i => z i-r) n-response F U (fun i => z i-r) n =
      response F W z n-response F U z n := by
  rw [response_shift _ _ _ sw,response_shift _ _ _ su,add_sub_add_comm,
    ←Finset.sum_sub_distrib,Finset.sum_eq_zero,add_zero]
  intro k hk
  rw [agree.response_eq hw hu _ _ _ (by have := Finset.mem_range.mp hk; omega),sub_self]

def diffMatrix (P : UnitsAt R) (r : R) (S : Finset ℕ) (W U : Side) (n : ℕ) :=
  contraction (matrix (dial P 0 r)) W S (ratios P) n -
    contraction (matrix (dial P 0 r)) U S (ratios P) n

theorem matrix_difference (P : UnitsAt R) (r : R)
    (sw : rowsOf p W) (su : rowsOf p U) (hw : Covers W S) (hu : Covers U S)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) :
    2*(correctionTerm P r W-correctionTerm P r U)=(-1:R)^n*diffMatrix P r S W U n := by
  have h := G_entries cw cu eq
  rw [correction_change P r hw hu cw cu eq,
    show shiftedRatios P r=(fun i => ratios P i-r) from rfl,response_diff _ _ _ sw su hw hu h,mul_left_comm,mul_sub,response_eq _ hw,response_eq _ hu,
    h.diagonal_eq hw hu _ _ _ (by omega),sub_sub_sub_cancel_right]
  rfl

omit [IsDomain R] in
lemma divisor_eq (P : UnitsAt R) (r : R) (eq : G labels W=G labels U) :
    divisor P r W=divisor P r U := by
  have he := congrArg (fun Q : R[X] => Q.coeff 0) (equal_div (shiftedRatios P r) eq)
  rwa [coeff_divX,coeff_divX] at he

end D7.RowRec
