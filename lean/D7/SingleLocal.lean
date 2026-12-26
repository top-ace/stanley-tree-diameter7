import D7.SingleScale

/-! # The two lowest coefficients of every normalized unmarked sum agree -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

def EqualPair (f : JointField) := ∃ a : LabelField, Ratio f a a

variable {f g : JointField}

lemma EqualPair.add (h : EqualPair f) (k : EqualPair g) : EqualPair (f+g) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,h.add k⟩

lemma EqualPair.sub (h : EqualPair f) (k : EqualPair g) : EqualPair (f-g) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a-b,h.sub k⟩

lemma EqualPair.scale (h : EqualPair f) (c : LabelField) : EqualPair (f*constY c) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a*c,by simpa using h.mul (fixed_ratio c)⟩

def localVar (b k : Kind) :=
  formalY^2 * variance (typeShare (scaleY b) (scaleZ b) k)

lemma local_main {b : Kind} (hb : 0<b.1) :
    ∃ a : LabelField, a≠0 ∧ Ratio (localVar b b) a a := by
  let _ := label_char_zero
  refine ⟨-1/(b.1:LabelField)^2,div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb.ne')),?_⟩
  rw [localVar,typeShare,scale_form,scalePoly,main_scalar,map_one,one_mul]
  exact flat_on hb

lemma local_var (b : Kind) {k : Kind} (hk : 0<k.1) : EqualPair (localVar b k) := by
  let _ := label_char_zero
  rw [localVar,typeShare,scale_form]
  by_cases h : scalar b k=1
  · rw [scalePoly,h,map_one,one_mul]
    exact ⟨_,flat_on hk⟩
  exact ⟨0,flat_off (by simpa [scalePoly,Polynomial.coeff_zero_eq_eval_zero] using h)⟩

lemma local_tips (b : Kind) (c : Row) :
    tipShares (scaleZ b) c=constY (tipShares (scaleB b) c) := by
  induction c using Multiset.induction_on with
  | empty => simp [tipShares,constY]
  | cons i c ih =>
    simp only [tipShares,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [ih,const_sum,scaleZ,terminal_const]

lemma local_sum (b : Kind) {L : Multiset Entry} (h : ∀ p∈L, admissible p) :
    EqualPair (formalY^2*squares (scaleY b) (scaleZ b) L) := by
  induction L using Multiset.induction_on with
  | empty =>
    rw [squares,Multiset.map_zero,Multiset.sum_zero,mul_zero]
    exact ⟨0,zero_ratio _⟩
  | cons p L ih =>
    rw [squares,Multiset.map_cons,Multiset.sum_cons,←squares,mul_add,←mul_assoc,local_tips,
      show (constY (tipShares (scaleB b) p.2))^2=constY ((tipShares (scaleB b) p.2)^2)
        by rw [constY,constY,map_pow,map_pow]]
    exact ((local_var b (h p (Multiset.mem_cons_self ..)).1).scale _).add
      (ih (fun k hk => h k (Multiset.mem_cons_of_mem hk)))

end D7.Single
