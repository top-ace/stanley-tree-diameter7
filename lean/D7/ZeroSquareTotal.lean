import D7.ZeroSquareSide

/-!
# The three diagonal products to second order

Combined terminal data determine the positive factors. Across all
zero children of the two halves the size classes control the first
two logarithmic coefficients of each remaining product.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def squareRows (A : Multiset Row) (p : ℕ) : R :=
  ((RowRec.group A p).map fun c => (RowRec.form RowRec.curve c)^2).sum

def CombinedSquares (s t u v : Trunk.Side) : Prop :=
  ∀ p, squareRows (zeroRows s + zeroRows t) p = squareRows (zeroRows u + zeroRows v) p

lemma square_lift (A : Multiset Row) (p : ℕ) :
    squareTotal labelZ A p = constY (embedY ℚ (squareRows A p)) := by
  have e (c : Row) : labelSum formalZ c = embedY ℚ (RowRec.form RowRec.curve c) := by
    simp [labelSum,formalZ,varY,RowRec.form,RowRec.curve,map_multiset_sum,Function.comp_def]
  simp [squareTotal,label_lift,e,squareRows,constY,map_multiset_sum]

lemma bright_all (s : Trunk.Side) : tips s = brightLabels s + (zeroRows s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tips,brightLabels,zeroRows,children]
  | cons b s ih =>
    rw [tips,Multiset.map_cons,Multiset.sum_cons,← tips,ih]
    by_cases hl : label b = 0 <;> by_cases hr : row b=0 <;>
      simp [hl,hr,brightLabels,zeroRows,children,add_assoc,add_left_comm]

variable {s t u v : Trunk.Side}

lemma stats_from (e : Aligned s t u v) (rows : Combined s t u v)
    (sq : CombinedSquares s t u v) :
    RowStats labelZ (zeroRows s + zeroRows t) (zeroRows u + zeroRows v) := by
  constructor
  · intro c hc
    rcases Multiset.mem_add.mp hc with h|h <;> exact zero_row_positive h
  · rw [RowRec.profile,RowRec.profile,Multiset.map_add,Multiset.map_add]
    exact congrArg₂ (· + ·) e.sizesA e.sizesB
  · exact rows
  · intro p
    rw [square_lift,square_lift,sq]

lemma combined_tips (rows : Combined s t u v) :
    (zeroRows s).sum + (zeroRows t).sum = (zeroRows u).sum + (zeroRows v).sum := by
  apply label_injective
  rw [label_sum_add,label_sum_add]
  simpa only [rowWeight,one_mul,label_total] using
    combined_rows formalZ rows (fun _ => 1)

lemma bright_totals (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    brightLabels s + brightLabels t = brightLabels u + brightLabels v := by
  have he := m.positive_types (aligned_centres e)
  rw [Multiset.map_add,Multiset.map_add] at he
  rw [neighbours_parts,neighbours_parts,neighbours_parts,neighbours_parts,
      add_add_add_comm,add_add_add_comm (b := (positive u).map childType),he] at heads
  have hd : direct s + direct t = direct u + direct v := by
    apply Multiset.map_injective tipType_inj
    rw [Multiset.map_add,Multiset.map_add]
    exact add_right_cancel heads
  have ht := m.tips
  rw [terminals,terminals,terminals,terminals,add_add_add_comm,add_add_add_comm (b:=tips u),hd] at ht
  have h := add_left_cancel ht
  rw [bright_all,bright_all,bright_all,bright_all,add_add_add_comm,
    add_add_add_comm (b:=(zeroRows u).sum),combined_tips rows] at h
  exact add_right_cancel h

lemma dark_add {K : Type} [Field K] (y z a : K) (A B : Multiset Row) (i : Fin 3) :
    darkPart y z a (A+B) i = darkPart y z a A i * darkPart y z a B i := by
  simp [darkPart]

lemma joint_bright {K : Type} [Field K] (y z : K) (i : Fin 3)
    (labels : brightLabels s + brightLabels t = brightLabels u + brightLabels v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    brightPart y z s i * brightPart y z t i = brightPart y z u i * brightPart y z v i := by
  simp only [brightPart]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (b:=((neighbours u).map (brightFactor y z i)).prod),
    ←terminal_series_add,←terminal_series_add,labels,← Multiset.prod_add,
    ←Multiset.prod_add,← Multiset.map_add,← Multiset.map_add,heads]

def polynomialSide := statePoly formalY labelZ formalA

lemma diagonal_two (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) (i : Fin 3) :
    SameTwo (polynomialSide s i * polynomialSide t i)
      (polynomialSide u i * polynomialSide v i) := by
  let h : CharZero JointField := by
    let _ := label_char_zero
    constructor
    intro m n eq
    apply Nat.cast_injective (R:=Polynomial LabelField)
    apply embedY_inj LabelField
    rw [map_natCast,map_natCast]
    exact eq
  have r : AllRegular formalY formalA := full_regular formalZ_ne
  have k := joint_bright formalY labelZ i (bright_totals m e rows heads) heads
  unfold polynomialSide
  rw [state_formula _ _ _ e.left.1,state_formula _ _ _ e.left.2,
    state_formula _ _ _ e.right.1,state_formula _ _ _ e.right.2,
    mul_mul_mul_comm,mul_mul_mul_comm (b:=darkPart _ _ _ (zeroRows u) i),k,← dark_add,← dark_add]
  exact (SameTwo.refl _).mul (compare_mixture _ _ _ _ (stats_from e rows sq) r.1
    (mix_base_ne _ _ r i))

end D7.Zero
