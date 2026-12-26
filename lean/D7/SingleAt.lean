import D7.SingleFactor

/-! # Regular specialization of the centre factors -/
noncomputable section
open DualNumber Polynomial
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {y z a : K} {s t : Trunk.Side}

lemma at_prod {I : Type} {r : K} (l : Multiset I) (u : I → RatY K) (v : I → K)
    (h : ∀ i∈l, AtValue r (u i) (v i)) : AtValue r (l.map u).prod (l.map v).prod := by
  induction l using Multiset.induction_on with
  | empty => simpa using RowRec.at_one r
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma terminal_at (z : K) (c : Trunk.Row) :
    AtValue 0 (terminalAxis (varY K) (constY z) c).fst 1 := by
  have he (x z : RatY K) : terminalAxis x z c=pin (State.terminalProd x z c) := by
    simp [terminalAxis,State.terminalProd,map_multiset_prod]
  rw [he,pin_fst]
  simpa [State.terminalProd] using at_prod (r:=(0:K)) c (fun i => 1+varY K*constY z^i) (fun _ => 1)
    (fun i _ => by simpa using (RowRec.at_one (0:K)).add ((at_var 0).mul ((at_literal 0 z).pow i)))

lemma axis_at {i : Fin 3} {b : K} (hy : y≠0) (h : leaves s=0)
    (k : AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst b) :
    AtValue 0 (axis (varY K) (constY y) (constY z) (constY a) i s).fst b := by
  rw [transit_formula _ _ _ _ (trans_regular z hy) h,TrivSqZeroExt.fst_mul,increment_fst,
    mul_one,TrivSqZeroExt.fst_mul] at k
  have e := terminal_at z (brightLabels s)
  have d := k.div e one_ne_zero
  rw [mul_div_cancel_left₀ _ (e.nonzero one_ne_zero),div_one] at d
  exact d

lemma tip_start (z : K) (j : ℕ) :
    AtValue 0 (tipSlope (varY K) (constY z) j) ((z-1)*z^j) := by
  have f := (at_literal (0:K) z).pow j
  simpa [tipSlope] using (((at_literal 0 z).sub (RowRec.at_one 0)).mul f).div
    ((RowRec.at_one _).add ((at_var _).mul f)) (by simp)

lemma form_start (z : K) (c : Trunk.Row) :
    AtValue 0 (form (tipSlope (varY K) (constY z)) c) ((z-1)*labelSum z c) := by
  rw [form,labelSum,←Multiset.sum_map_mul_left]
  exact at_sum _ _ _ (fun i _ => tip_start z i)

lemma labelZ_ne : labelZ≠1 := by
  have h := formal_regular 0 1 (by decide)
  simpa using h

lemma direct_injective (e : directSlope (varY JointField) (constY labelZ) s =
    directSlope (varY JointField) (constY labelZ) t) : direct s=direct t := by
  have a := form_start labelZ (direct s)
  rw [←directSlope,e] at a
  have h := mul_left_cancel₀ (sub_ne_zero.mpr labelZ_ne) (a.unique (form_start labelZ (direct t)))
  rw [label_lift,label_lift] at h
  exact label_injective (C_injective (embedY_inj LabelField h))

end D7.Single
