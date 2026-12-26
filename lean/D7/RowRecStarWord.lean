import D7.RowRecStarFar
import D7.ZeroStarIsolates

/-!
# Weighted projections of the terminal polynomials

An ordered list of test directions supplies a product of row forms.
Agreement of the coordinate moments gives agreement for every such
list shorter than the number of rows.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

variable {A U : Side} {m : ℕ}

def multiForm (L : List Vector) (c : Row) := (L.map (fun v => form v c)).prod

def wordValue (A : Side) (L : List Vector) (I : Row) :=
  mass A (fun c => atom c I * multiForm L c)

lemma multi_cons (L : List Vector) (v : Vector) (c : Row) :
    multiForm (v :: L) c=form v c*multiForm L c := by simp [multiForm]

lemma word_value_step {S : Finset ℕ} (w : Covers A S) (L : List Vector) (I : Row) (v : Vector) :
    wordValue A (v::L) I = ∑ i∈S, v i*wordValue A L (i ::ₘ I) := by
  unfold wordValue
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [multi_cons,form_sum_finite c S (w c hc) v,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [atom_cons,col]
  ring

lemma Agree.words (h : Agree A U m) (L : List Vector) (I : Row)
    (lt : L.length + I.card < m) : wordValue A L I=wordValue U L I := by
  induction L generalizing I with
  | nil =>
    simpa [wordValue,mass,multiForm,table] using h I (by simpa using lt)
  | cons v L ih =>
    let S := A.sum.toFinset ∪ U.sum.toFinset
    have a : Covers A S := (cover_self A).enlarge Finset.subset_union_left
    have b : Covers U S := (cover_self U).enlarge Finset.subset_union_right
    rw [word_value_step a,word_value_step b]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih _ (by rw [Multiset.card_cons];rw [List.length_cons] at lt;omega)]

lemma Agree.projections (h : Agree A U m) (L : List Vector) (lt : L.length<m) :
    mass A (multiForm L)=mass U (multiForm L) := by
  simpa [wordValue,atom] using h.words L 0 (by simpa using lt)

def sampleCoeff (A : Side) (z : ℚ) (j n : ℕ) (L : List Vector) :=
  mass A (fun c => multiForm L c * ((terminalSeries 1 z c)^j).coeff n)

lemma sample_empty (A : Side) (z : ℚ) (j n : ℕ) :
    sampleCoeff A z j n [] = ((A.map fun c => terminalSeries 1 z c^j).sum).coeff n := by
  induction A using Multiset.induction_on with
  | empty => simp [sampleCoeff,mass]
  | cons c A ih =>
    rw [sampleCoeff,mass_cons,←sampleCoeff,ih,Multiset.map_cons,Multiset.sum_cons,coeff_add]
    simp [multiForm]

lemma sample_power (A : Side) (z : ℚ) (j : ℕ) (L : List Vector) :
    sampleCoeff A z j 0 L=mass A (multiForm L) := by
  apply mass_congr
  intro c _
  rw [coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero]
  have r := (D7.Zero.terms_at_one z c).base
  rw [r,one_pow,mul_one]

end D7.RowRec
