import D7.RowRecMasks

/-! # Double selections and ordered pairs -/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

lemma double_pick (q : ℕ → R) (c : Row) :
    2*twoPick q c=(form q c)^2-form (fun i => q i^2) c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty,form]
  | cons a c ih =>
    rw [pick_cons]
    simp only [form,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    linear_combination ih

def matrix (F : Frame R) (i j : ℕ) := Hub.psi F.w (term F i*term F j)

lemma close_double (F : Frame R) (c : Row) :
    2*pairWeight F c =
      form (fun i => form (matrix F i) c) c-form (fun i => matrix F i i) c := by
  have he := congrArg (Hub.psi F.w) (double_pick (term F) c)
  rw [two_mul,map_add,←two_mul,map_sub,sq] at he
  rw [pairWeight,he]
  have hmul (x : R[X]) : Hub.psi F.w (x*form (term F) c) =
      form (fun j => Hub.psi F.w (x*term F j)) c := by
    rw [form,←Multiset.sum_map_mul_left,map_multiset_sum,Multiset.map_map]; rfl
  have hfirst : Hub.psi F.w (form (term F) c * form (term F) c)=
      form (fun i => form (matrix F i) c) c := by
    rw [form,←Multiset.sum_map_mul_right,map_multiset_sum,Multiset.map_map]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i _
    exact hmul _
  rw [hfirst]
  congr 1
  simp [form,matrix,sq,map_multiset_sum,Multiset.map_map]

def response (F : Frame R) (W : Side) (z : ℕ → R) (k : ℕ) :=
  mass W (fun c => pairWeight F c*form z c^k)

variable [Algebra ℚ R]

def contraction (M : ℕ → ℕ → R) (W : Side) (S : Finset ℕ) (z : ℕ → R) (k : ℕ) :=
  ∑ i∈S, ∑ j∈S, M i j * mask W (i ::ₘ j ::ₘ 0) z k

def diagonalTerm (M : ℕ → ℕ → R) (W : Side) (S : Finset ℕ) (z : ℕ → R) (k : ℕ) :=
  ∑ i∈S, M i i * mask W (i ::ₘ 0) z k

lemma response_eq (F : Frame R) {W : Side} {S : Finset ℕ} (hw : Covers W S) (z : ℕ → R) (k : ℕ) :
    2*response F W z k = contraction (matrix F) W S z k-diagonalTerm (matrix F) W S z k := by
  rw [response,←mass_scale,contraction,diagonalTerm]
  simp only [mask,←mass_scale]
  simp only [←mass_sum]
  rw [←mass_sub]
  apply mass_congr
  intro c hc
  rw [←mul_assoc,close_double,sub_mul,form_sum_finite c S (hw c hc),
    form_sum_finite c S (hw c hc) (fun i => matrix F i i),Finset.sum_mul,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [form_sum_finite c S (hw c hc),Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [atom_next,show atom c 0=1 by simp [atom],map_one]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp only [atom_next,show atom c 0=1 by simp [atom],map_one]
    ring

variable {W U : Side} {S : Finset ℕ} {m : ℕ}

lemma Agree.diagonal_eq (h : Agree W U m) (hw : Covers W S) (hu : Covers U S)
    (M : ℕ → ℕ → R) (z : ℕ → R) (k : ℕ) (lt : k+1<m) :
    diagonalTerm M W S z k=diagonalTerm M U S z k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [h.mask_eq hw hu _ _ _ (by simp; omega)]

lemma Agree.contraction_eq (h : Agree W U m) (hw : Covers W S) (hu : Covers U S)
    (M : ℕ → ℕ → R) (z : ℕ → R) (k : ℕ) (lt : k+2<m) :
    contraction M W S z k=contraction M U S z k := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h.mask_eq hw hu _ _ _ (by simp; omega)]

lemma Agree.response_eq [IsDomain R] [CharZero R] (h : Agree W U m)
    (hw : Covers W S) (hu : Covers U S) (F : Frame R) (z : ℕ → R) (k : ℕ) (lt : k+2<m) :
    response F W z k=response F U z k := by
  apply mul_left_cancel₀ (show (2:R)≠0 from two_ne_zero)
  rw [RowRec.response_eq F hw,RowRec.response_eq F hu,h.contraction_eq hw hu _ _ _ lt,
    h.diagonal_eq hw hu _ _ _ (by omega)]

end D7.RowRec
