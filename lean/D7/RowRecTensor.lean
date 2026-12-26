import D7.RowRecResidueEdge

/-!
# Ordered label moments

Repeated labels in an ordered moment are independent choices. A single
polarization redistributes one power of a general test vector to a
specified label. Iterating gives every tensor entry below the row count.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def atom (c I : Row) : ℚ := (I.map (col c)).prod

def table (W : Side) (I : Row) : ℚ := (W.map (fun c => atom c I)).sum

def weightedMoment (W : Side) (I : Row) (z : Vector) (k : ℕ) : ℚ :=
  (W.map fun c => atom c I*form z c^k).sum

def weightedLine (W : Side) (I : Row) (z : Vector) (i k : ℕ) : Poly :=
  (W.map fun c => C (atom c I)*(C (form z c)+C (col c i)*X)^(k+1)).sum

lemma atom_cons (c I : Row) (i : ℕ) :
    atom c (i ::ₘ I)=col c i*atom c I := by simp [atom]

lemma weighted_cons (W : Side) (c I : Row) (z : Vector) (k : ℕ) :
    weightedMoment (c ::ₘ W) I z k = atom c I*form z c^k+weightedMoment W I z k := by
  simp [weightedMoment]

lemma line_at (W : Side) (I : Row) (z : Vector) (i k : ℕ) (t : ℚ) :
    eval t (weightedLine W I z i k)=weightedMoment W I (fun j => z j+t*coordinate i j) (k+1) := by
  induction W using Multiset.induction_on with
  | empty => simp [weightedLine,weightedMoment]
  | cons c W ih =>
    rw [weightedLine,Multiset.map_cons,Multiset.sum_cons,eval_add,←weightedLine,ih,
      weighted_cons,form_linear,col_form,eval_mul,eval_pow,eval_add,eval_mul,eval_C,
      eval_C,eval_C,eval_X,mul_comm (col c i)]

lemma line_coeff (W : Side) (I : Row) (z : Vector) (i k : ℕ) :
    (weightedLine W I z i k).coeff 1=((k:ℚ)+1)*weightedMoment W (i ::ₘ I) z k := by
  induction W using Multiset.induction_on with
  | empty => simp [weightedLine,weightedMoment]
  | cons c W ih =>
    rw [weightedLine,Multiset.map_cons,Multiset.sum_cons,coeff_add,←weightedLine,ih,
      weighted_cons,atom_cons,coeff_C_mul,affine_coeff]
    simp
    ring

variable {W U : Side} {m : ℕ}

lemma Below.all_weighted (lw : Below W U m) (card : W.card=U.card) (I : Row)
    (z : Vector) (k : ℕ) (lt : I.card+k<m) :
    weightedMoment W I z k=weightedMoment U I z k := by
  induction I using Multiset.induction_on generalizing z k with
  | empty =>
    rcases eq_zero_or_pos k with rfl|hk
    · simp [weightedMoment,atom,Multiset.map_const',card]
    · simpa [weightedMoment,rowMoment,atom,moment,Multiset.map_map] using
        lw z k hk (by simpa using lt)
  | cons i I ih =>
    rw [Multiset.card_cons] at lt
    have he : weightedLine W I z i k=weightedLine U I z i k := by
      apply Polynomial.funext
      intro t
      rw [line_at,line_at,ih _ (k+1) (by omega)]
    apply mul_left_cancel₀ (show (k:ℚ)+1≠0 by positivity)
    rw [←line_coeff,←line_coeff,he]

theorem Below.all_entries (lw : Below W U m) (card : W.card=U.card) (I : Row)
    (lt : I.card<m) : table W I=table U I := by
  simpa [table,weightedMoment] using lw.all_weighted card I 0 0 (by simpa using lt)

lemma G_lower (same : W.card=U.card) (eq : G labels W=G labels U) :
    Below W U W.card := by
  intro z k hk lt
  have hg : G z W=G z U := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval z)) eq
    have he : (MvPolynomial.eval z) ∘ labels=z := funext fun _ => MvPolynomial.eval_X _
    rwa [specialize_G,specialize_G,he] at h
  rw [G,G,(transform_injective z 1).eq_iff] at hg
  have he (i : ℕ) (hi : i<W.card) :
      (elementary (W.map (form z))).coeff i=(elementary (U.map (form z))).coeff i := by
    rw [←reverse_coeff _ _ (by rw [Multiset.card_map]; omega),
      ←reverse_coeff _ _ (by rw [Multiset.card_map]; omega),Multiset.card_map,Multiset.card_map,
      ←full,←full,←same,show W.card-i=W.card-i-1+1 by omega,←coeff_divX,←coeff_divX,hg]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h := newton_first (L:=W.map (form z)) (M:=U.map (form z)) hk
      (fun j hj hj' => ih j hj' hj (hj'.trans lt))
    rw [he k lt,sub_self,mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

def Agree (W U : Side) (m : ℕ) : Prop := ∀ I : Row, I.card<m → table W I=table U I

lemma table_add (A B : Side) (I : Row) : table (A+B) I=table A I+table B I := by simp [table]

lemma Agree.add {A B : Side} (w : Agree W U m) (a : Agree A B m) :
    Agree (W+A) (U+B) m := by
  intro I lt
  rw [table_add,table_add,w I lt,a I lt]

theorem G_entries (hw : W.card=m) (hu : U.card=m) (eq : G labels W=G labels U) :
    Agree W U m := by
  have same := hw.trans hu.symm
  subst m
  exact (G_lower same eq).all_entries same

end D7.RowRec
