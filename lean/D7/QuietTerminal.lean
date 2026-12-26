import D7.QuietEdges

/-! # Reading a count of children from a centre residue -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_zero at_sum)

variable {s t u v : Side} {b : Kind}

lemma opposite_tip {z : LabelField} (h : z≠0) (n : z≠1) :
    response z⁻¹=1-response z := by
  unfold response
  have k := inv_ne_one.mpr n
  field_simp
  ring

lemma opposite_tips (h : 0<b.2) (c : Row) (f : ∀ i ∈ c, 0 < i) :
    tipShares (scaleA b) c=(c.card:LabelField)-tipShares (formalZ^b.2) c := by
  induction c using Multiset.induction_on with
  | empty => simp [tipShares]
  | cons i c ih =>
    have hp := Nat.mul_pos h (f i (Multiset.mem_cons_self ..))
    have ne : (formalZ^b.2)^i ≠1 := by
      rw [←pow_mul]
      exact fun eq => hp.ne' (independent_powers ℚ (show formalZ^(b.2*i) = formalZ^0 by
        rw [eq,pow_zero]))
    have n := pow_ne_zero i (pow_ne_zero b.2 (show formalZ≠0 from varY_ne ℚ))
    simp only [tipShares,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_succ] at ih ⊢
    rw [ih (fun j hj => f j (Multiset.mem_cons_of_mem hj))]
    unfold scaleA
    rw [inv_pow,opposite_tip n ne]
    ring

lemma tips_zero {d : ℕ} (hd : 0<d) (c : Row) (f : ∀ i ∈ c, 0 < i) :
    AtValue (0:ℚ) (tipShares (formalZ^d) c) 0 := by
  have r : AtValue (0:ℚ) (tipShares (formalZ^d) c) (c.map (fun _ => (0:ℚ))).sum := by
    apply at_sum
    intro i hi
    have a := ((at_var (0:ℚ)).pow d).pow i
    rw [zero_pow hd.ne',zero_pow (f i hi).ne'] at a
    have g := a.div (a.sub (RowRec.at_one _)) (by simp)
    rw [zero_div] at g
    exact g
  simpa [Multiset.map_const'] using r

lemma at_count (n : ℕ) : AtValue (0:ℚ) (n:LabelField) n := by
  simpa [constY] using at_literal (0:ℚ) n

lemma reading_zero (hd : 0<b.1) (hh : 0<b.2) (s : Side) :
    AtValue (0:ℚ) (neighbourReading b s) ((widths s).card:ℚ) := by
  have g := (tips_zero hd (direct s) (fun _ => State.direct_pos s)).add
    ((at_count (widths s).card).sub (tips_zero hh (widths s) (widths_positive s)))
  rw [neighbourReading,opposite_tips hh _ (widths_positive s)]
  simpa only [zero_add,sub_zero,scaleB] using g

def rationalResidue (b k : Kind) : ℚ := if scalar b k=1 then (k.1:ℚ)⁻¹ else 0

lemma residue_zero (b k : Kind) :
    AtValue (0:ℚ) (residueAt b k) (rationalResidue b k) := by
  rw [residueAt,rationalResidue]
  split
  · have h : constY (k.1:ℚ)⁻¹=(k.1:LabelField)⁻¹ := by
      let f := (embedY ℚ).comp Polynomial.C
      change f (k.1:ℚ)⁻¹=_
      rw [map_inv₀,map_natCast]
    rw [←h]
    exact at_literal _ _
  exact at_zero _

end D7.Quiet
