import D7.ZeroBareSoloSlope

/-!
# Detecting whether the distinguished centre has direct terminals

A change of the switch forces the positive child to have size one.
The two coefficient equations then imply a polynomial identity whose
value at z = 1 forces the other switch to vanish. Substitution back
into the linear equation would change the number of terminal labels.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

lemma switch_on {s : Trunk.Side} (h : direct s=0) : emptySwitch s=1 := by
  simp [emptySwitch,h]

lemma switch_off {s : Trunk.Side} (h : direct s≠0) : emptySwitch s=0 :=
  zero_pow (mt Multiset.card_eq_zero.mp h)

lemma value_one (l : Row) : eval 1 (labelColumn l) = l.card := by
  induction l using Multiset.induction_on with
  | empty => simp [labelColumn,RowRec.form]
  | cons i l ih =>
    simp [labelColumn,RowRec.form,RowRec.curve,add_comm] at ih ⊢
    rw [ih,add_comm]

lemma value_sample (l : Row) (z : ℚ) : eval z (labelColumn l) = labelSum z l := by
  induction l using Multiset.induction_on with
  | empty => simp [labelColumn,RowRec.form,labelSum]
  | cons i l ih =>
    simp [labelColumn,RowRec.form,RowRec.curve,labelSum] at ih ⊢
    exact ih

lemma signed_ne {z : ℚ} (hz : 1<z) (q : ℕ) : signedPower q z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (sub_ne_zero.mpr hz.ne'))

lemma polynomial_on_grid {P Q : R} (h : ∀ z : ℚ, 1<z → eval z P=eval z Q) : P=Q := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  exact fun _ hz => h _ hz

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.switch_condition (m : StarSolo s t u v j k)
    (ht : direct t=0) (hv : direct v≠0) {z : ℚ} (hz : 1<z) :
    let q := (zeroRows s).card
    let A := emptySwitch s
    let r := signedPower q z
    j.2.card=1 ∧ (A-r)*(labelSum z j.2-z^j.1) = q*A ∧
      (A-r)*(labelSum z j.2-labelSum z k.2)+z^j.1*r=0 := by
  have a := m.first_probe hz.ne'
  have b := m.second_probe hz.ne'
  dsimp only at a b ⊢
  rw [switch_on ht,switch_off hv,sub_zero,mul_one] at a
  rw [switch_on ht,switch_off hv,mul_one,mul_zero,add_zero] at b
  have h : z^j.1 * signedPower (zeroRows s).card z ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hz).ne') (signed_ne hz _)
  have l : j.2.card=1 := by
    have hp := m.size
    by_contra hn
    rw [switch_zero (by omega),zero_mul,zero_mul,zero_add] at a
    exact h a
  have e : shortSwitch j.2.card=1 := by simp [l,shortSwitch]
  rw [e,one_mul] at a b
  have ne : labelSum z j.2-labelSum z k.2 ≠ 0 := by
    intro he
    rw [he,mul_zero,zero_add] at a
    exact h a
  refine ⟨l,?_,a⟩
  apply mul_right_cancel₀ ne
  linear_combination labelSum z j.2*a-b

lemma StarSolo.switch_impossible (m : StarSolo s t u v j k) (ht : direct t=0) (hv : direct v≠0) :
    False := by
  let q := (zeroRows s).card
  let A := emptySwitch s
  have size := (m.switch_condition ht hv (z:=2) (by norm_num)).1
  have hp : 0 < q := by
    have k := Multiset.card_pos.mpr m.long
    rwa [zero_widths] at k
  have e : (C A-(-1:R)^q*(X-1)^q)*(labelColumn j.2-X^j.1) = C ((q:ℚ)*A) := by
    apply polynomial_on_grid
    intro z hz
    simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_neg,eval_one,eval_X,value_sample]
    exact (m.switch_condition ht hv hz).2.1
  have g := congrArg (eval 1) e
  rw [eval_mul,eval_sub (p:=labelColumn _),value_one,size,Nat.cast_one,eval_X_pow,
    one_pow,sub_self,mul_zero,eval_C] at g
  have ha := (mul_eq_zero.mp g.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
  have u : labelColumn j.2-labelColumn k.2 = X^j.1 := by
    apply polynomial_on_grid
    intro z hz
    rw [eval_sub,value_sample,value_sample,eval_X_pow]
    have r := (m.switch_condition ht hv hz).2.2
    change (A-signedPower q z)*_ + z^j.1*signedPower q z=0 at r
    rw [ha] at r
    apply mul_left_cancel₀ (signed_ne hz q)
    linear_combination -r
  have l := congrArg (eval 1) u
  rw [eval_sub,value_one,value_one,m.sizes,sub_self,eval_X_pow,one_pow] at l
  exact zero_ne_one l

lemma StarSolo.switch (m : StarSolo s t u v j k) : direct t=0 ↔ direct v=0 :=
  ⟨fun h => not_not.mp (m.switch_impossible h),fun h => not_not.mp (m.swap.switch_impossible h)⟩

end D7.Zero
