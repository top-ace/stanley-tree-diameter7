import D7.RowRecMatrix

/-!
# Dividing the product at its marked row

For the k-th weighted replacement S_k we have
X S_k + S_(k+1) = full * sum_c Q(c)L(c)^k.
At positive coefficients the right sides agree for k<m-2. The
coefficient of X is therefore read at the monic end of S_(m-2).
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] (F : Frame R) (z : ℕ → R)

def markedPoly (W : Side) (k : ℕ) :=
  swing z (fun c => pairWeight F c*form z c^k) W

lemma marked_cons (c : Row) (W : Side) (k : ℕ) :
    markedPoly F z (c ::ₘ W) k =
      C (pairWeight F c*form z c^k)*full z W + headFactor z c*markedPoly F z W k := by
  rw [markedPoly,swing,replace_cons,head_prod]; rfl

lemma marked_step (W : Side) (k : ℕ) :
    X*markedPoly F z W k+markedPoly F z W (k+1)=
      C (response F W z k)*full z W := by
  induction W using Multiset.induction_on with
  | empty => simp [markedPoly,swing,replace_empty,response,mass]
  | cons c W ih =>
    have hr : response F (c ::ₘ W) z k=pairWeight F c*form z c^k+response F W z k := by
      rw [response,mass_cons]; rfl
    rw [marked_cons,marked_cons,hr,
      show full z (c ::ₘ W)=(X+C (form z c))*full z W by rw [full,Multiset.map_cons,product_cons]; rfl,
      headFactor,pow_succ,map_add]
    simp only [map_mul]
    linear_combination (X+C (form z c))*ih

lemma marked_top [Nontrivial R] (W : Side) (k n : ℕ) (card : W.card=n+1) :
    (markedPoly F z W k).coeff n=response F W z k := by
  rw [markedPoly,swing,replaceOne]
  change (lcoeff R n) (W.map (fun c => C (pairWeight F c*form z c^k) *
      ((W.erase c).map (headFactor z)).prod)).sum = _
  rw [map_multiset_sum,Multiset.map_map,response,mass]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  change (C (pairWeight F c*form z c^k)*((W.erase c).map (headFactor z)).prod).coeff n=_
  have top := (product_monic ((W.erase c).map (form z))).coeff_natDegree
  change (full z (W.erase c)).coeff (full z (W.erase c)).natDegree = 1 at top
  rw [full_degree,Multiset.card_erase_of_mem hc,card,Nat.pred_succ] at top
  rw [head_prod,coeff_C_mul,top,mul_one]

lemma equal_div [Nontrivial R] [Algebra ℚ R] {W U : Side} (eq : G labels W=G labels U) :
    (full z W).divX=(full z U).divX := by
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ R) z
  have e : φ ∘ labels=z := funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
  have he := congrArg (Polynomial.map φ) eq
  rwa [specialize_G,specialize_G,e,G,G,(transform_injective z 1).eq_iff] at he

variable [IsDomain R] [CharZero R] [Algebra ℚ R] {W U : Side} {S : Finset ℕ} {n : ℕ}

lemma descend (hw : Covers W S) (hu : Covers U S) (cw : W.card=n+2) (cu : U.card=n+2)
    (eq : G labels W=G labels U) (k j : ℕ) (sum : k+j=n) :
    (markedPoly F z W k).coeff (k+1)-(markedPoly F z U k).coeff (k+1)=
      (-1:R)^j*(response F W z n-response F U z n) := by
  induction j generalizing k with
  | zero =>
    rw [Nat.add_zero] at sum
    rw [sum,marked_top _ _ _ _ _ cw,marked_top _ _ _ _ _ cu,pow_zero,one_mul]
  | succ j ih =>
    have h := congrArg (fun P : R[X] => P.coeff (k+1+1)) (marked_step F z W k)
    have g := congrArg (fun P : R[X] => P.coeff (k+1+1)) (marked_step F z U k)
    rw [coeff_add,coeff_X_mul,coeff_C_mul] at h g
    rw [←coeff_divX (p:=full z W),equal_div z eq,coeff_divX] at h
    rw [(G_entries cw cu eq).response_eq hw hu F z k (by omega)] at h
    rw [pow_succ]
    linear_combination h-g-ih (k+1) (by omega)

theorem correction_change (P : UnitsAt R) (r : R) (hw : Covers W S) (hu : Covers U S)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) :
    correctionTerm P r W-correctionTerm P r U =
      (-1:R)^n*(response (dial P 0 r) W (shiftedRatios P r) n-
        response (dial P 0 r) U (shiftedRatios P r) n) := by
  have e := descend (dial P 0 r) (shiftedRatios P r) hw hu cw cu eq 0 n (by omega)
  simpa only [markedPoly,pow_zero,mul_one,correctionTerm] using e

end D7.RowRec
