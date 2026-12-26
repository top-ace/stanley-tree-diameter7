import D7.ZeroStarFinite

/-!
# The double pole of an isolate

After multiplying the logarithmic second coefficient by the square
of the vanishing factor, only the negative square of the first
coefficient remains. No assumption on the spoke sizes is needed.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec
open D7.Trunk (zeroRows)

variable {K : Type} [Field K] {r y z a : K} {Y Z A : RatY K}

lemma scaled_second_at {P : Polynomial (RatY K)} {p : Polynomial K}
    {L b l q : RatY K} {w : K} (h : AtThree r P p)
    (t : TwoTerms P b l q) (hb : b≠0) (hl : AtValue r L 0) (hw : AtValue r (L/b) w) :
    AtValue r (L^2*q) (-(w*p.coeff 1)^2) := by
  have e : L^2*q=L*(L/b)*(2*P.coeff 2)-((L/b)*P.coeff 1)^2 := by
    rw [t.twice,t.slope]
    field_simp
    ring
  have hn : AtValue r 2 (2:K) := by simpa [one_add_one_eq_two] using (at_one r).add (at_one r)
  rw [e]
  simpa only [zero_mul,zero_sub] using
    ((hl.mul hw).mul (hn.mul h.last)).sub ((hw.mul h.next).pow 2)

lemma at_three_terminal (hy : AtValue r Y y) (hz : AtValue r Z z) (c : Row) :
    AtThree r (terminalSeries Y Z c) (terminalSeries y z c) :=
  at_three_prod c _ _ (fun i _ =>
    (at_three_C hy).add ((at_three_X r).mul (at_three_C (hz.pow i))))

lemma at_three_mixture (hy : AtValue r Y y) (hz : AtValue r Z z) (ha : AtValue r A a)
    (c : Row) :
    AtThree r (mixture Y Z (mixLeft Y 0) (mixRight Y A 0) c)
      (mixture y z (mixLeft y 0) (mixRight y a 0) c) :=
  (((at_three_one r).add ((at_three_X r).mul (at_three_C (hy.pow _)))).mul
    (at_three_terminal (at_one r) hz c)).add
  ((((at_three_one r).add (at_three_X r)).mul (at_three_C ha)).mul
    (at_three_terminal hy hz c))

lemma slot_regular : AllRegular labelZ (starTilt formalZ) := by
  have h : formalZ≠0 := varY_ne _
  refine ⟨constY_ne h,starTilt_ne _,tilt_regular formalZ_ne formal_powers,?_⟩
  intro p _
  have v := tilt_at formalZ formalZ formalZ_ne
  rw [sub_self,zero_div] at v
  exact ((at_literal formalZ formalZ).add (v.mul ((at_literal _ formalZ).pow p))).nonzero
    (by simpa using h)

lemma slot_ratio {p : ℕ} (hp : 0<p) (k : ℕ) :
    AtValue (slotRoot formalZ p)
      (slotDen p/mixBase labelZ (mixLeft labelZ 0) (mixRight labelZ (starTilt formalZ) 0) k)
      (if p=k then 1 else 0) := by
  rw [mix_at_zero]
  change AtValue _ (slotDen p/slotDen k) _
  by_cases h : p=k
  · subst k
    have hn : slotDen p≠0 := (slot_regular.2.2.1 p hp).1
    rw [div_self hn,ite_eq_left rfl]
    exact at_one _
  have w := (slotDen_zero hp).div ((at_one _).add ((off_root hp).mul
    ((at_literal _ formalZ).pow k))) (off_other h)
  rw [zero_div] at w
  rw [ite_eq_right h]
  exact w

lemma slot_slope {p : ℕ} {c : Row} (hc : p=c.card) :
    (mixture formalZ (slotRoot formalZ p) (mixLeft formalZ 0)
      (mixRight formalZ (-(formalZ^p)⁻¹) 0) c).coeff 1 =
    (formalZ^p-1)+(1-formalZ⁻¹)*labelSum (slotRoot formalZ p) c := by
  have h : formalZ≠0 := varY_ne _
  rw [mixture_one _ _ _ _ h,←hc]
  simp [mixA,mixB,mixLeft,mixRight,one_product_coeff,coeff_one,coeff_zero_eq_eval_zero,eval_pow,
    inv_mul_cancel₀ (pow_ne_zero _ h),sub_eq_add_neg]

def slotSquare (p : ℕ) (c : Row) : LabelField :=
  if p=c.card then -((formalZ^p-1)+(1-formalZ⁻¹)*labelSum (slotRoot formalZ p) c)^2 else 0

lemma slot_square {p : ℕ} (hp : 0<p) {c : Row} (hc : 0<c.card) :
    AtValue (slotRoot formalZ p)
      (slotDen p^2*mixSecond labelZ formalY (mixLeft labelZ 0)
        (mixRight labelZ (starTilt formalZ) 0) c) (slotSquare p c) := by
  have hb := mix_base_ne _ _ slot_regular 0 _ hc
  have t := terms_mixture labelZ formalY _ _ slot_regular.1 c hb
  have h := scaled_second_at (at_three_mixture (at_literal _ formalZ) (at_var _) (off_root hp) c)
    t hb (slotDen_zero hp) (slot_ratio hp c.card)
  unfold slotSquare
  by_cases e : p=c.card
  · rw [ite_eq_left e,one_mul,slot_slope e] at h
    rw [ite_eq_left e]
    exact h
  rw [ite_eq_right e,zero_mul,zero_pow (by decide : 2≠0),neg_zero] at h
  rw [ite_eq_right e]
  exact h

lemma slot_square_rows {p : ℕ} (hp : 0<p) (s : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p^2*rowSecond labelZ formalY (starTilt formalZ) s)
      (((zeroRows s).map (slotSquare p)).sum) := by
  rw [rowSecond,←Multiset.sum_map_mul_left]
  apply at_sum
  intro c h
  exact slot_square hp (zero_row_positive h)

end D7.Zero
