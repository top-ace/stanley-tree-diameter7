import D7.RowRecFew

/-!
# The reciprocal directions of a complete monic record

A deleted-constant row of degree p is equivalent to its moments in
directions y_1 through y_(p-1). The direction y_0 records its size.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def reciprocalPower (j : ℕ) : Vector := fun a => reciprocal a ^ j

def negativeRoots (c : Row) : Multiset ℚ := c.map (fun a => -reciprocal a)

lemma negative_product (c : Row) : product (negativeRoots c) = monicRow c := by
  simp [negativeRoots,product,monicRow,sub_eq_add_neg,Multiset.map_map]

lemma neg_moment (c : Row) (j : ℕ) :
    moment (negativeRoots c) j = (-1:ℚ)^j*form (reciprocalPower j) c := by
  induction c using Multiset.induction_on with
  | empty => simp [moment,negativeRoots,form]
  | cons a c ih =>
    rw [negativeRoots,Multiset.map_cons,moment_cons,←negativeRoots,ih,
      show form (reciprocalPower j) (a ::ₘ c) =
        reciprocal a^j+form (reciprocalPower j) c by simp [form,reciprocalPower]]
    rw [neg_eq_neg_one_mul (reciprocal a),mul_pow,mul_add]

lemma reverse_coeff (L : Multiset ℚ) (i : ℕ) (hi : i≤L.card) :
    (product L).coeff (L.card-i) = (elementary L).coeff i := by
  induction L using Multiset.induction_on generalizing i with
  | empty =>
    have hi' : i=0 := by simpa using hi
    simp [hi',product,elementary]
  | cons a L ih =>
    cases i with
    | zero =>
      have e := (product_monic (a ::ₘ L)).coeff_natDegree
      rw [product_degree] at e
      rw [Nat.sub_zero,e,elementary_zero]
    | succ i =>
      rw [Multiset.card_cons] at hi
      rw [Multiset.card_cons,Nat.add_sub_add_right,product_cons,add_mul,coeff_add,coeff_C_mul,
        elementary_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
        ih i (by omega)]
      rcases eq_or_lt_of_le (show i≤L.card by omega) with rfl|lt
      · rw [Nat.sub_self,coeff_X_mul_zero,coeff_eq_zero_of_natDegree_lt
          (Nat.lt_succ_of_le (elementary_bound L))]
      · rw [show L.card-i=L.card-(i+1)+1 by omega,coeff_X_mul,ih (i+1) lt]

lemma record_coeff (c : Row) (i : ℕ) (hi : i<c.card) :
    (N c).coeff (c.card-i)=(elementary (negativeRoots c)).coeff i := by
  have h := reverse_coeff (negativeRoots c) i (by simpa [negativeRoots] using hi.le)
  rw [negative_product,show (negativeRoots c).card=c.card from Multiset.card_map _ _] at h
  rw [N,coeff_sub,coeff_C,ite_eq_right (Nat.sub_pos_of_lt hi).ne',sub_zero,h]

theorem N_powers {c d : Row} (size : c.card=d.card) (eq : N c=N d) :
    ∀ j, 0<j → j<c.card → form (reciprocalPower j) c=form (reciprocalPower j) d := by
  have same : ∀ j, 0<j → j<c.card → moment (negativeRoots c) j=moment (negativeRoots d) j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj lt
      have he := newton_first (L:=negativeRoots c) (M:=negativeRoots d) hj
        (fun k hk hlt => ih k hlt hk (hlt.trans lt))
      rw [←record_coeff c j lt,←record_coeff d j (by omega),eq,size,sub_self,mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  intro j hj lt
  have h := same j hj lt
  rw [neg_moment,neg_moment] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

theorem powers_N {c d : Row} (size : c.card=d.card)
    (same : ∀ j, 0<j → j<c.card → form (reciprocalPower j) c=form (reciprocalPower j) d) :
    N c=N d := by
  have h : ∀ j, 0<j → j<c.card → moment (negativeRoots c) j=moment (negativeRoots d) j := by
    intro j hj lt
    rw [neg_moment,neg_moment,same j hj lt]
  ext i
  rcases eq_zero_or_pos i with rfl|hi
  · simp [N]
  rcases le_or_gt i c.card with le|gt
  · have hc := record_coeff c (c.card-i) (by omega)
    have hd := record_coeff d (c.card-i) (by omega)
    rw [show c.card-(c.card-i)=i by omega] at hc
    rw [show d.card-(c.card-i)=i by omega] at hd
    rw [hc,hd,newton_low h _ (by omega)]
  · rw [N,N,coeff_sub,coeff_sub,coeff_C,coeff_C,coeff_eq_zero_of_natDegree_lt
      (p:=monicRow c) (by rwa [monicRow_degree]),coeff_eq_zero_of_natDegree_lt
      (p:=monicRow d) (by rw [monicRow_degree]; omega),ite_eq_right hi.ne',ite_eq_right hi.ne']

def tests (p : ℕ) : Submodule ℚ Vector :=
  Submodule.span ℚ (Set.range fun i : Fin p => reciprocalPower i.val)

lemma test_power {i p : ℕ} (hi : i<p) : reciprocalPower i ∈ tests p :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

lemma N_test {c d : Row} {p : ℕ} (hc : c.card=p) (hd : d.card=p) (eq : N c=N d)
    {z : Vector} (hz : z ∈ tests p) : form z c=form z d := by
  apply Submodule.span_induction (R:=ℚ) (p:=fun v _ => form v c=form v d) _ _ _ _ hz
  · rintro _ ⟨i,rfl⟩
    dsimp only
    rcases eq_zero_or_pos i.val with hi|hi
    · rw [hi,show reciprocalPower 0=(fun _ => 1) by funext a; simp [reciprocalPower],
        form_const,form_const,hc,hd]
    · exact N_powers (hc.trans hd.symm) eq _ hi (hc.symm ▸ i.isLt)
  · simp [form]
  · intro x y _ _ he hf
    simp only [form,Pi.add_apply,Multiset.sum_map_add] at he hf ⊢
    rw [he,hf]
  · intro a x _ he
    simp only [form,Pi.smul_apply,smul_eq_mul,Multiset.sum_map_mul_left] at he ⊢
    rw [he]

end D7.RowRec
