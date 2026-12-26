import D7.ZeroFlipSlope

/-!
# The two origins in the slope coordinates

A crest dividing the corrected factor would still divide it after
the change of variables and cancellation of the common powers of D.
At D = 0 their quotient would be nonzero at U = 0. Restricting to
U = 0 therefore fixes the size of the proposed row exactly.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def vanishOrder (n : ℕ) (p : Uni) : Prop := ∃ f : Uni, p = X^n * f ∧ eval 0 f ≠ 0

lemma order_mul {i j : ℕ} {p q : Uni} (a : vanishOrder i p) (b : vanishOrder j q) :
    vanishOrder (i+j) (p*q) := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨g,rfl,hg⟩ := b
  exact ⟨f*g,by rw [pow_add,mul_mul_mul_comm],by rw [eval_mul];exact mul_ne_zero hf hg⟩

lemma order_unique {i j : ℕ} {p : Uni} (a : vanishOrder i p) (b : vanishOrder j p) : i=j := by
  obtain ⟨f,rfl,hf⟩ := a
  obtain ⟨g,h,hg⟩ := b
  exact le_antisymm (exact_order hg h.symm) (exact_order hf h)

lemma order_zero {p : Uni} (h : eval 0 p ≠ 0) : vanishOrder 0 p :=
  ⟨p,by simp,h⟩

lemma order_difference {i : ℕ} (h : 0 < i) : vanishOrder 1 (-1+(1+X:Uni)^i) := by
  have hd : X ∣ (-1+(1+X:Uni)^i) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp [eval_pow]
  obtain ⟨f,hf⟩ := hd
  refine ⟨f,by rw [pow_one,hf],?_⟩
  rw [←coeff_zero_eq_eval_zero,←coeff_X_mul f 0,←hf]
  simp [coeff_one_add_X_pow,coeff_one,h.ne']

lemma collapse_T : collapse shiftedT = -1 := by simp [collapse,shiftedT]

lemma collapse_slope_order {a : Row} (h : ∀ i ∈ a, 0 < i) :
    vanishOrder a.card (collapse (slopeLabels a)) := by
  induction a using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [collapse,slopeLabels,powers,RowRec.product]
  | cons i a ih =>
    have e := order_difference (h i (Multiset.mem_cons_self ..))
    have d := ih (fun p hp => h p (Multiset.mem_cons_of_mem hp))
    rw [slope_labels_cons,Multiset.card_cons,add_comm]
    simpa only [collapse,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
      Polynomial.map_one,map_X,show shiftedT.map (evalRingHom 0) = -1 from collapse_T] using
      order_mul e d

lemma collapse_crest_order {c : Row} (h : validRow c) :
    vanishOrder c.card (collapse (slopeCrest c)) := by
  have e : collapse (slopeCrest c) = collapse (slopeLabels c) := by
    simp [collapse,slopeCrest]
  rw [e]
  exact collapse_slope_order h.2

lemma collapse_mul (p q : Bi) : collapse (p*q) = collapse p * collapse q :=
  Polynomial.map_mul _

lemma collapse_crests_order {L : Multiset Row} (h : ∀ c ∈ L, validRow c) :
    vanishOrder (rowTotal L) (collapse (slopeCrests L)) := by
  induction L using Multiset.induction_on with
  | empty =>
    apply order_zero
    simp [collapse,slopeCrests]
  | cons c L ih =>
    rw [slopeCrests,Multiset.map_cons,Multiset.prod_cons,←slopeCrests,rowTotal,
      Multiset.map_cons,Multiset.sum_cons,collapse_mul]
    exact order_mul (collapse_crest_order (h c (Multiset.mem_cons_self ..)))
      (ih (fun d hd => h d (Multiset.mem_cons_of_mem hd)))

lemma collapse_passive_order {L : Multiset Row} (h : ∀ c ∈ L, validRow c) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) :
    vanishOrder (rowTotal L + a.card) (collapse (slopePassive L a)) := by
  have e : collapse (slopePassive L a) = collapse (slopeCrests L) * collapse (slopeLabels a) := by
    unfold slopePassive slopeExtra
    split_ifs <;> simp [collapse,zero_pow hL.ne']
  rw [e]
  exact order_mul (collapse_crests_order h) (collapse_slope_order ha)

lemma distinct_initial {p q : Bi} {n : ℕ} (hp : eval 0 p ≠ 0) (hd : p ∣ X^n * q) : p ∣ q := by
  induction n with
  | zero => simpa using hd
  | succ n ih =>
    obtain ⟨f,hf⟩ := hd
    rw [pow_succ',mul_assoc] at hf
    have hx : X ∣ p * f := ⟨_,hf.symm⟩
    have hn : ¬X ∣ p := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact hp
    obtain ⟨g,rfl⟩ := (prime_X.dvd_or_dvd hx).resolve_left hn
    rw [mul_left_comm p] at hf
    exact ih ⟨g,mul_left_cancel₀ X_ne_zero hf⟩

lemma slope_dvd {c : Row} (hc : validRow c) {L : Multiset Row} (hL : 0 < L.card)
    {a : Row} (hd : crest c ∣ passiveCode L a) : slopeCrest c ∣ slopePassive L a := by
  have e := _root_.map_dvd rotate hd
  rw [rotate_crest,rotate_passive hL] at e
  apply distinct_initial (n:=L.card) _ ((dvd_mul_left _ _).trans e)
  rw [slope_crest_zero hc]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) X_ne_zero

lemma collapse_at_zero (p : Bi) : eval 0 (collapse p) = eval 0 (eval 0 p) := by
  rw [←coeff_zero_eq_eval_zero,collapse_coeff,coeff_zero_eq_eval_zero]

lemma slope_dvd_size {c : Row} (hc : validRow c) {L : Multiset Row}
    (h : ∀ b ∈ L, validRow b) (hL : 0 < L.card)
    {a : Row} (ha : ∀ i ∈ a, 0 < i) (hd : crest c ∣ passiveCode L a) :
    c.card = rowTotal L + a.card := by
  obtain ⟨q,hq⟩ := slope_dvd hc hL hd
  have e := congrArg (eval 0) hq
  rw [slope_passive_zero h,eval_mul,slope_crest_zero hc,mul_right_comm] at e
  have he := mul_right_cancel₀ X_ne_zero e
  have hn : eval 0 (collapse q) ≠ 0 := by
    rw [collapse_at_zero]
    have ht := congrArg (eval 0) he
    rw [eval_pow,eval_neg,eval_one,eval_mul] at ht
    exact right_ne_zero_of_mul (ht ▸ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have k := collapse_passive_order h hL ha
  rw [hq,collapse_mul] at k
  have u := order_mul (collapse_crest_order hc) (order_zero hn)
  rw [add_zero] at u
  exact order_unique u k

end D7.Zero
