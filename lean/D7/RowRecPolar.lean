import D7.RowRecRolle

/-!
# Polarizing lower moments of actual rows

A rational direction may be replaced by x+t y. Extracting coefficients
then gives every mixed moment of the same total degree. In particular a
basis direction records the multiplicity of one specified label.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def coordinate (i j : ℕ) : ℚ := if i=j then 1 else 0

lemma form_coordinate (i : ℕ) (c : Row) : form (coordinate i) c=(c.count i:ℚ) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons j c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih,Multiset.count_cons]
    by_cases h : i=j <;> simp [coordinate,h,add_comm]

lemma form_linear (x y : Vector) (t : ℚ) (c : Row) :
    form (fun i => x i+t*y i) c=form x c+t*form y c := by
  rw [form,Multiset.sum_map_add,Multiset.sum_map_mul_left]; rfl

def rowMoment (W : Side) (z : Vector) (k : ℕ) := moment (W.map (form z)) k

def Below (W U : Side) (h : ℕ) : Prop :=
  ∀ z k, 0<k → k<h → rowMoment W z k=rowMoment U z k

lemma Below.symm {W U : Side} {h : ℕ} (h₀ : Below W U h) : Below U W h :=
  fun z k hk lt => (h₀ z k hk lt).symm

lemma rowMoment_cons (c : Row) (W : Side) (z : Vector) (k : ℕ) :
    rowMoment (c ::ₘ W) z k=(form z c)^k+rowMoment W z k := by
  rw [rowMoment,Multiset.map_cons,moment_cons]; rfl

lemma rowMoment_add (W U : Side) (z : Vector) (k : ℕ) :
    rowMoment (W+U) z k=rowMoment W z k+rowMoment U z k := by
  simp [rowMoment,moment]

lemma Below.cancel {W U : Side} {h : ℕ} (h₀ : Below W U h) : Below (W-U) (U-W) h := by
  intro z k hk lt
  apply add_right_cancel (b:=rowMoment (W∩U) z k)
  rw [←rowMoment_add,←rowMoment_add,Multiset.sub_add_inter,Multiset.inter_comm,
    Multiset.sub_add_inter,h₀ z k hk lt]

lemma affine_coeff (a b : ℚ) (i j : ℕ) :
    ((C a+C b*X)^(i+j)).coeff j = ((i+j).choose j:ℚ)*a^i*b^j := by
  by_cases hb : b=0
  · subst b
    rw [map_zero,zero_mul,add_zero,←map_pow,coeff_C]
    cases j <;> simp
  have e : C a+C b*X=C b*(X+C (a/b)) := by
    rw [mul_add,←map_mul,mul_div_cancel₀ _ hb,add_comm]
  rw [e,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow,Nat.add_sub_cancel,pow_add,div_pow]
  field_simp

def affineSum (W : Side) (x y : Vector) (k : ℕ) : Poly :=
  (W.map fun c => (C (form x c)+C (form y c)*X)^k).sum

def mixed (W : Side) (x y : Vector) (i j : ℕ) :=
  (W.map fun c => (form x c)^i*(form y c)^j).sum

lemma affine_eval (W : Side) (x y : Vector) (t : ℚ) (k : ℕ) :
    eval t (affineSum W x y k)=rowMoment W (fun i => x i+t*y i) k := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,affineSum]
  | cons c W ih =>
    rw [affineSum,Multiset.map_cons,Multiset.sum_cons,eval_add,←affineSum,ih,rowMoment_cons,
      form_linear,eval_pow,eval_add,eval_mul,eval_X,eval_C,eval_C,mul_comm (form y c)]

lemma affine_extract (W : Side) (x y : Vector) (i j : ℕ) :
    (affineSum W x y (i+j)).coeff j = ((i+j).choose j : ℚ)*mixed W x y i j := by
  induction W using Multiset.induction_on with
  | empty => simp [mixed,affineSum]
  | cons c W ih =>
    rw [affineSum,Multiset.map_cons,Multiset.sum_cons,coeff_add,←affineSum,ih,affine_coeff]
    unfold mixed
    rw [Multiset.map_cons,Multiset.sum_cons]
    ring

theorem Below.mixed {W U : Side} {h : ℕ} (h₀ : Below W U h) (x y : Vector) (i j : ℕ)
    (pos : 0 < i+j) (lt : i+j<h) : mixed W x y i j=mixed U x y i j := by
  have h : affineSum W x y (i+j)=affineSum U x y (i+j) := by
    apply Polynomial.funext
    intro t
    rw [affine_eval,affine_eval,h₀ _ _ pos lt]
  apply mul_left_cancel₀ (show ((i+j).choose j : ℚ)≠0 from
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  rw [←affine_extract,←affine_extract,h]

theorem Below.aggregate {W U : Side} {h : ℕ} (h₀ : Below W U h) (hh : 2≤h) :
    W.sum=U.sum := by
  apply Multiset.ext'
  intro i
  apply Nat.cast_injective (R:=ℚ)
  rw [←form_coordinate,←form_coordinate,form_sum,form_sum]
  exact h₀ (coordinate i) 1 (by decide) hh

theorem Below.recover {W U : Side} {h : ℕ} (h₀ : Below W U h)
    (same : W.card=U.card) (lt : W.card<h) : W=U := by
  apply separate_rows
  intro r
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,same]
  · intro j hj hle
    rw [Multiset.card_map] at hle
    exact h₀ _ j hj (hle.trans_lt lt)

end D7.RowRec
