import D7.RowRecPowers

/-!
# Passing between monic records and restricted moments

The restriction to the reciprocal directions is encoded by a polynomial
in an auxiliary variable. Its coefficients recover the individual
records without postulating a matching valid for all test directions.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def rowsOf (p : ℕ) (W : Side) := ∀ c∈W, c.card=p

lemma group_rows (A : Side) (p : ℕ) : rowsOf p (group A p) :=
  fun _ h => (Multiset.mem_filter.mp h).2.symm

lemma rowsOf.add {p : ℕ} {W U : Side} (a : rowsOf p W) (b : rowsOf p U) :
    rowsOf p (W+U) := fun c h => (Multiset.mem_add.mp h).elim (a c) (b c)

lemma transport {α β : Type*} {W U : Side} {f : Row → α} {g : Row → β}
    (h : W.map f=U.map f) (compat : ∀ c∈W, ∀ d∈U, f c=f d → g c=g d) : W.map g=U.map g := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at h
  induction h with
  | zero => rfl
  | @cons c d W U eq _ ih =>
    have he := compat c (by simp) d (by simp) eq
    rw [Multiset.map_cons,Multiset.map_cons,he,
      ih (fun a ha b hb => compat a (Multiset.mem_cons.mpr (Or.inr ha))
        b (Multiset.mem_cons.mpr (Or.inr hb)))]

lemma records_test {p : ℕ} {W U : Side} (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) {z : Vector} (hz : z∈tests p) :
    W.map (form z)=U.map (form z) :=
  transport same (fun c hc d hd he => N_test (sw c hc) (su d hd) he hz)

def probeVector (p : ℕ) (r : ℚ) : Vector :=
  ∑ i ∈ Finset.range p, r^i • reciprocalPower i

def probeCode (p : ℕ) (c : Row) : Poly :=
  ∑ i ∈ Finset.range p, C (form (reciprocalPower i) c)*X^i

lemma probeVector_mem (p : ℕ) (r : ℚ) : probeVector p r ∈ tests p := by
  apply Submodule.sum_mem
  exact fun i hi => Submodule.smul_mem _ _ (test_power (Finset.mem_range.mp hi))

lemma probeCode_coeff (p : ℕ) (c : Row) {i : ℕ} (hi : i<p) :
    (probeCode p c).coeff i=form (reciprocalPower i) c := by
  rw [probeCode,finsetSum_coeff,Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hi),
    coeff_C_mul_X_pow,ite_eq_left rfl]
  exact fun _ _ ne => by rw [coeff_C_mul_X_pow,ite_eq_right ne.symm]

lemma probeCode_eval (p : ℕ) (r : ℚ) (c : Row) :
    eval r (probeCode p c)=form (probeVector p r) c := by
  induction c using Multiset.induction_on with
  | empty => simp [probeCode,form]
  | cons a c ih =>
    have he (z : Vector) : form z (a ::ₘ c)=z a+form z c := by simp [form]
    rw [he,←ih]
    simp only [probeCode,he,map_add,add_mul,Finset.sum_add_distrib,eval_add,
      eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,probeVector,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

lemma probeCode_full (p : ℕ) (r : ℚ) (W : Side) :
    (product (W.map (probeCode p))).map (evalRingHom r)=full (probeVector p r) W := by
  induction W using Multiset.induction_on with
  | empty => simp [product,full]
  | cons c W ih =>
    rw [Multiset.map_cons,product_cons,Polynomial.map_mul,Polynomial.map_add,map_X,map_C,
      show evalRingHom r (probeCode p c)=form (probeVector p r) c from probeCode_eval _ _ _,
      ih]
    simp only [full,Multiset.map_cons,product_cons]

theorem recover_records {p : ℕ} {W U : Side} (sw : rowsOf p W) (su : rowsOf p U)
    (same : ∀ z∈tests p, W.map (form z)=U.map (form z)) : W.map N=U.map N := by
  have matchCodes : W.map (probeCode p)=U.map (probeCode p) := by
    apply product_injective
    ext1
    apply Finsupp.ext
    intro i
    apply Polynomial.funext
    intro r
    have he := same _ (probeVector_mem p r)
    change evalRingHom r ((product (W.map (probeCode p))).coeff i) =
      evalRingHom r ((product (U.map (probeCode p))).coeff i)
    rw [←coeff_map,←coeff_map,probeCode_full,probeCode_full,full,full,he]
  apply transport matchCodes
  intro c hc d hd he
  apply powers_N ((sw c hc).trans (su d hd).symm)
  intro j _ lt
  rw [sw c hc] at lt
  rw [←probeCode_coeff _ c lt,←probeCode_coeff _ d lt,he]

theorem test_exclusion {W U : Side} {p h : ℕ} (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.card=U.card) (cap : W.card=h) (hp : 0<p) (hh : 2≤h)
    (low : Below W U h) (restricted : ∀ z∈tests p, rowMoment W z h=rowMoment U z h) : W=U := by
  apply few_rows hh hp sw _ low (Or.inl cap.le)
  apply recover_records sw su
  intro z hz
  apply moments_determine
  · rw [Multiset.card_map,Multiset.card_map,same]
  · intro j hj le
    rw [Multiset.card_map,cap] at le
    rcases eq_or_lt_of_le le with rfl|lt
    · exact restricted z hz
    · exact low z j hj lt

end D7.RowRec
