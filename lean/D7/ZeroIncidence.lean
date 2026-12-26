import D7.PeelLink
import D7.StatePositive

/-!
# A pole test for the second zero centre in a star

At x = v = 1, y = 2 and z = 1+t the auxiliary weight equals
2(1−t)/t. The ordinary entries of a zero child have one pole in t.
Its third entry has none. The following normalization clears these
poles before taking a constant coefficient.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def pole (t : ℚ) := (2-2*t)/t
def poleFactor : R := 2-2*X

def ordinaryTip (b : Limb) : R := State.terminalProd 1 (1+X) (row b)
def markedTip (b : Limb) : R := 2^(row b).card * (1+X)^label b * ordinaryTip b
def thirdTip (b : Limb) : R := 0^label b * State.starProd 1 2 (1+X) (row b)

def clearBranch (b : Limb) : Fin 3 → R :=
  if b = 0 then State.tip (1+X) else
    ![X^zeroChild b * (ordinaryTip b + markedTip b) + poleFactor * thirdTip b,
      2*X^zeroChild b * (ordinaryTip b + markedTip b) + poleFactor * thirdTip b,
      2*ordinaryTip b + markedTip b - 3*thirdTip b]

def clearSide (s : Trunk.Side) (i : Fin 3) : R := (s.map fun b => clearBranch b i).prod

def atSide (t : ℚ) (s : Trunk.Side) := State.upperThree 1 1 2 (1+t) (pole t) s

lemma pole_rule {t : ℚ} (ht : t ≠ 0) : t * pole t = 2-2*t := by
  rw [pole, mul_div_cancel₀ _ ht]

lemma pole_condition {t : ℚ} (ht : t ≠ 0) :
    (2:ℚ)*(1+1) + pole t = (1+t) * (1+1+pole t) := by
  linear_combination -(pole_rule ht)

lemma eval_tips (t : ℚ) (b : Limb) :
    eval t (ordinaryTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 0 ∧
    eval t (markedTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 1 ∧
    eval t (thirdTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 2 := by
  obtain ⟨a,c,d⟩ := State.three_below 1 1 2 (1+t) (pole t) b
  rw [a,c,d]
  simp [ordinaryTip,markedTip,thirdTip,State.terminalProd,State.starProd,
    eval_multiset_prod,eval_mul,eval_pow]

lemma eval_pole_term {t : ℚ} (ht : t ≠ 0) {b : Limb} (hb : b ≠ 0) :
    eval t (poleFactor * thirdTip b) = t^zeroChild b * pole t * eval t (thirdTip b) := by
  by_cases h : label b=0
  · simp [zeroChild,hb,h,poleFactor,eval_mul,pole_rule ht]
  simp [thirdTip,zero_pow h]

lemma eval_branch {t : ℚ} (ht : t ≠ 0) (b : Limb) (i : Fin 3) :
    eval t (clearBranch b i) =
      (if i=2 then 1 else t^zeroChild b) * State.message 1 1 2 (1+t) (pole t) 2 b i := by
  by_cases hb : b=0
  · subst b
    have k : State.message 1 1 2 (1+t) (pole t) 2 (0:Limb) = State.tip (1+t) := rfl
    rw [k]
    rcases State.states i with rfl|rfl|rfl <;> simp [clearBranch,zeroChild,State.tip]
  have e := eval_pole_term ht hb
  rw [eval_mul] at e
  obtain ⟨a,c,d⟩ := eval_tips t b
  rw [d] at e
  rw [clearBranch,ite_eq_right hb,State.three_limb 1 1 2 (1+t) (pole t) hb]
  rcases State.states i with rfl|rfl|rfl <;>
    norm_num [State.transfer,eval_mul,eval_pow,e,a,c,d] <;> ring

lemma eval_side {t : ℚ} (ht : t ≠ 0) (s : Trunk.Side) (i : Fin 3) :
    eval t (clearSide s i) =
      (if i=2 then 1 else t^(widths s).card) * atSide t s i := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,atSide,State.upperThree,widths,zeroRows,children]
  | cons b s ih =>
    rw [clearSide,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_branch ht,← clearSide,ih,
      atSide,atSide,State.upper_cons,← count_zeroChild,← count_zeroChild,Multiset.map_cons,
      Multiset.sum_cons,pow_add]
    split <;> ring

end D7.Zero
