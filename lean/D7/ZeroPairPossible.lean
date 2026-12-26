import D7.ZeroPairIncidence

/-!
# The only possible discrepancy on an unequal edge

The two candidate higher centres each have one positive child. At
Z = 1 the row sizes agree. Comparing the lowest powers of Y and
then cancelling the nonzero change forces both child degrees to be
the smaller centre degree, and the higher degree is twice as large.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk

structure Exchange (s t u v : Trunk.Side) (j k : Tag) : Prop extends EdgePair s t u v where
  smaller : degree s < degree t
  different : direct t ≠ direct v
  first : positive t={j}
  second : positive v={k}

variable {s t u v : Trunk.Side} {j k : Tag}

lemma EdgePair.exchange (m : EdgePair s t u v) (d : degree s < degree t)
    (h : direct t ≠ direct v) : ∃ j k, Exchange s t u v j k := by
  have h' : degree u < degree v := by rwa [←m.headA,←m.headB]
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (m.high_single d h)
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (m.inverse.high_single h' (Ne.symm h))
  exact ⟨j,k,m,d,h,hj,hk⟩

lemma Exchange.same_card (m : Exchange s t u v j k) :
    (direct t).card=(direct v).card :=
  solo_counts m.headB (congrArg Multiset.card m.sizesB) (by rw [m.first,m.second];simp)

lemma Exchange.change_ne (m : Exchange s t u v j k) : directChange t v ≠ 0 :=
  sub_ne_zero.mpr (label_injective.ne m.different)

def childColumn (j : Tag) := (X:Polynomial LabelField)^j.2.card * C (formalZ^j.1)

lemma Exchange.high_change (m : Exchange s t u v j k) :
    centreChange t v = C (directChange t v) + (childColumn j-childColumn k) := by
  rw [centreChange,direct_term,direct_term,m.first,m.second,directChange,map_sub]
  simp only [neighbourPoly,Multiset.map_singleton,Multiset.sum_singleton,childType,childColumn]
  ring

lemma Exchange.key (m : Exchange s t u v j k) :
    X^(degree t-degree s) * ((1-X^degree s)*C (directChange t v)) =
      (1-X^(degree t-degree s)) * (childColumn j-childColumn k) := by
  have e := m.divided m.smaller
  have h := m.combined_change m.smaller
  rw [m.high_change] at h e
  have k := eq_sub_of_add_eq h
  rw [k,show 1-(X:Polynomial LabelField)^degree t =
      1-X^(degree t-degree s)*X^degree s by rw [←pow_add,Nat.sub_add_cancel m.smaller.le]] at e
  linear_combination e

lemma Exchange.first_test (m : Exchange s t u v j k) :
    (2:R)^(degree t-degree s) * ((1-2^degree s)*(labelColumn (direct t)-labelColumn (direct v))) =
      (1-(2:R)^(degree t-degree s)) *
        (2^j.2.card*X^j.1 - 2^k.2.card*X^k.1) := by
  have q := congrArg (eval 2) m.key
  simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X_pow,childColumn,directChange] at q
  have f (c : Row) : labelSum formalZ c = embedY ℚ (labelColumn c) := by
    simp [labelSum,formalZ,varY,labelColumn,RowRec.form,RowRec.curve,map_multiset_sum,
      Function.comp_def]
  apply embedY_inj ℚ
  let _ := label_char_zero
  simp only [map_mul,map_pow,map_ofNat,map_sub,map_one]
  rw [f,f] at q
  exact q

lemma Exchange.equal_size (m : Exchange s t u v j k) : j.2.card=k.2.card := by
  have k := congrArg (eval 1) m.first_test
  simp only [eval_mul,eval_sub,eval_one,eval_pow,eval_ofNat,value_one,m.same_card,
    sub_self,mul_zero,eval_X,one_pow,mul_one] at k
  have e := one_lt_pow₀ (by norm_num : (1:ℚ)<2) (Nat.sub_pos_of_lt m.smaller).ne'
  have v := (mul_eq_zero.mp k.symm).resolve_left (sub_ne_zero.mpr e.ne)
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective (sub_eq_zero.mp v)

lemma Exchange.monomial (m : Exchange s t u v j k) :
    X^(degree t-degree s) * ((1-X^degree s)*C (directChange t v)) =
      X^j.2.card * ((1-X^(degree t-degree s))*C (formalZ^j.1-formalZ^k.1)) := by
  rw [m.key,childColumn,childColumn,←m.equal_size,map_sub]
  ring

lemma Exchange.relation (m : Exchange s t u v j k) :
    j.2.card=degree s ∧ k.2.card=degree s ∧ degree t=degree s+degree s ∧
      directChange t v=formalZ^j.1-formalZ^k.1 := by
  have hs : 0 < degree s := centre_positive m.compare.left
  have hr := Nat.sub_pos_of_lt m.smaller
  have hn : formalZ^j.1-formalZ^k.1 ≠ 0 := by
    intro h
    have e := m.monomial
    rw [h,map_zero,mul_zero,mul_zero] at e
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (mul_ne_zero (on_ne LabelField hs) (C_ne_zero.mpr m.change_ne)) e
  have a : eval 0 ((1-X^degree s)*C (directChange t v)) ≠ 0 := by
    simpa only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hs.ne',sub_zero,one_mul,eval_C]
      using m.change_ne
  have b : eval 0 ((1-X^(degree t-degree s))*C (formalZ^j.1-formalZ^k.1)) ≠ 0 := by
    simpa only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hr.ne',sub_zero,one_mul,eval_C]
      using hn
  have u := le_antisymm (State.exact_order a m.monomial) (State.exact_order b m.monomial.symm)
  have e := m.monomial
  rw [u] at e
  have q := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e
  have diff := congrArg (eval 0) q
  simp only [eval_mul,eval_sub,eval_one,eval_X_pow,zero_pow hs.ne',zero_pow hr.ne',sub_zero,
    one_mul,eval_C] at diff
  rw [diff] at q
  have p := mul_right_cancel₀ (C_ne_zero.mpr hn) q
  have l := congrArg natDegree (sub_right_inj.mp p)
  rw [natDegree_X_pow,natDegree_X_pow] at l
  have hh := m.equal_size
  exact ⟨by omega,by omega,by omega,diff⟩

end D7.Zero
