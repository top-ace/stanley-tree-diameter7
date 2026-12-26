import D7.RowRecWords
import Mathlib.Data.Finsupp.Lex

/-!
# Laurent exponents of the ordered selections

The w_i are independent. The exponent of z_i=w_(i+1)/w_i is a
first difference. In these coordinates the marked pair changes the
exponent by e_(i+j)-e_(i+1)-e_(j+1), ordered first by the smaller
index and then by the larger index.
-/

noncomputable section
namespace D7.RowRec

abbrev Expo := Lex (ℕ →₀ ℤ)
abbrev Laurent := AddMonoidAlgebra ℚ Expo

lemma laurent_char : CharZero Laurent where
  cast_injective := by
    intro i j h
    apply Nat.cast_injective (R:=ℚ)
    apply (algebraMap ℚ Laurent).injective
    rwa [map_natCast,map_natCast]

def unitVec (i : ℕ) : Expo := toLex (Finsupp.single i 1)

def stepVec (i : ℕ) : Expo := unitVec (i+1)-unitVec i

def score (c : Row) : Expo := (c.map stepVec).sum

def correctionVec (i j : ℕ) : Expo := unitVec (i+j)-unitVec (i+1)-unitVec (j+1)

lemma score_cons (i : ℕ) (c : Row) : score (i ::ₘ c)=stepVec i+score c := by simp [score]

lemma score_zero (c : Row) : ofLex (score c) 0= -(c.count 0:ℤ) := by
  induction c using Multiset.induction_on with
  | empty => simp [score]
  | cons i c ih =>
    rw [score_cons,ofLex_add,Finsupp.add_apply,ih,Multiset.count_cons]
    by_cases he : i=0
    · subst i; simp [stepVec,unitVec]
    · simp [stepVec,unitVec,he,Ne.symm he]

lemma score_succ (c : Row) (k : ℕ) :
    ofLex (score c) (k+1)=(c.count k:ℤ)-c.count (k+1) := by
  induction c using Multiset.induction_on with
  | empty => simp [score]
  | cons i c ih =>
    rw [score_cons,ofLex_add,Finsupp.add_apply,ih,Multiset.count_cons,Multiset.count_cons]
    simp only [stepVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> push_cast <;> omega

lemma score_injective : Function.Injective score := by
  intro c d h
  apply Multiset.ext'
  intro i
  induction i with
  | zero =>
    have he := score_zero c
    rw [h,score_zero] at he
    omega
  | succ k ih =>
    have he := score_succ c k
    rw [h,score_succ,ih] at he
    omega

lemma score_before {c : Row} {i : ℕ} (least : ∀ j∈c, i≤j) {k : ℕ} (hk : k < i) :
    ofLex (score c) k=0 := by
  have count (a : ℕ) (lt : a < i) : c.count a=0 :=
    Multiset.count_eq_zero.mpr (fun hm => not_lt_of_ge (least _ hm) lt)
  cases k with
  | zero => rw [score_zero,count _ hk]; simp
  | succ k => rw [score_succ,count _ hk,count k (by omega)]; simp

lemma score_least {c : Row} {i : ℕ} (least : ∀ j∈c, i≤j) :
    ofLex (score c) i= -(c.count i:ℤ) := by
  cases i with
  | zero => exact score_zero _
  | succ k =>
    have hk : c.count k=0 := Multiset.count_eq_zero.mpr
      (fun h => Nat.not_succ_le_self k (least k h))
    rw [score_succ,hk]; simp

lemma minimum_order {c d : Row} {i j : ℕ} (hi : i∈c) (hc : ∀ k∈c, i≤k)
    (hd : ∀ k∈d, j≤k) (lt : i<j) : score c<score d := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i,fun k hk => ?_,?_⟩
  · rw [score_before hc hk,score_before hd (hk.trans lt)]
  · rw [score_least hc,score_before hd lt]
    have := Multiset.count_pos.mpr hi
    omega

lemma vec_symm (i j : ℕ) : correctionVec i j=correctionVec j i := by
  rw [correctionVec,correctionVec,Nat.add_comm i j,sub_right_comm]

lemma vec_first {i j r s : ℕ} (hi : 2 ≤ i) (hij : i≤j) (hrs : r≤s) (lt : i<r) :
    correctionVec i j<correctionVec r s := by
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨i+1,fun k hk => ?_,?_⟩
  · simp only [correctionVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> omega
  · simp only [correctionVec,unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply]
    split_ifs <;> omega

lemma vec_second {i j s : ℕ} (hi : 2 ≤ i) (lt : j<s) :
    correctionVec i j<correctionVec i s := by
  rw [correctionVec,correctionVec,sub_right_comm,sub_right_comm (unitVec (i+s)),
    sub_lt_sub_iff_right]
  apply Finsupp.Lex.lt_iff.mpr
  refine ⟨j+1,fun k hk => ?_,?_⟩ <;>
    simp only [unitVec,ofLex_sub,ofLex_toLex,Finsupp.sub_apply,Finsupp.single_apply] <;>
    split_ifs <;> omega

end D7.RowRec
