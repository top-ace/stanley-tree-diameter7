import D7.StateTraceShare

/-!
# The correction from a zero child

The common third state drops out in the difference of the two
scores. The ordinary terms contain one deformation parameter for
every terminal, so only singleton rows contribute to that difference.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def shade (a : ℚ) (k : TracePoly) (w : Jet) (c : Row) :=
  testDark (south a) (north a) k w c
def shadeBase (a : ℚ) := 2*north a - south a
def shadeLow (a : ℚ) (c : Row) := score (shade a 1 (south a) c)
def shadeDiff (a : ℚ) (c : Row) := score (shade a 2 (north a) c) - shadeLow a c
def shadeDelta (a : ℚ) (s : Side) := ((zeroRows s).map (shadeDiff a)).sum

variable {a : ℚ} {c : Row}

lemma south_fst (a : ℚ) : (south a).fst = a := rfl
lemma north_fst (a : ℚ) : (north a).fst = a := rfl
lemma south_snd (a : ℚ) : (south a).snd = 0 := rfl
lemma north_snd (a : ℚ) : (north a).snd = 1 := rfl
lemma two_fst : (2:Jet).fst = 2 := rfl
lemma two_snd : (2:Jet).snd = 0 := rfl

lemma shadeBase_fst (a : ℚ) : (shadeBase a).fst = a := by
  rw [shadeBase,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,two_fst,north_fst,south_fst]
  ring

def shadePart (a : ℚ) (w : Jet) (c : Row) :=
  needleRow (south a) c + needle w * 2^c.card * needleRow (north a) c

lemma shade_rule (a : ℚ) (k : TracePoly) (w : Jet) (c : Row) :
    shade a k w c = X^c.card*(k*shadePart a w c) +
      needleGas (south a) (north a) * starProd (needle (south a)) 2 (1+X) c := by
  rw [shade,testDark,darkTerm,needle_row,needle_row,shadePart]
  ring

lemma shade_zero (a : ℚ) (k : TracePoly) (w : Jet) (hc : 0<c.card) :
    eval 0 (shade a k w c) = shadeBase a := by
  have g : eval 0 (starProd (needle (south a)) 2 (1+X) c) = 1 := by
    rw [starProd,eval_multiset_prod,Multiset.map_map]
    apply Multiset.prod_eq_one
    intro p hp
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hp
    simp [needle]
    norm_num
  rw [shade_rule,eval_add,eval_mul,eval_pow,eval_X,zero_pow hc.ne',zero_mul,zero_add,
    eval_mul,g,mul_one,needleGas,shadeBase]
  simp

lemma shade_scored (ha : a < 0) (k : TracePoly) (w : Jet) (hc : 0<c.card) :
    Scored (shade a k w c) (shadeBase a) (score (shade a k w c)) :=
  scored (shade_zero a k w hc) (unit_jet (by rw [shadeBase_fst];exact ha.ne))

lemma shade_part_fst (ha : a < 0) (c : Row) (w : Jet) :
    (eval 0 (shadePart a w c)).fst = (1-2^c.card)*residue a c := by
  rw [shadePart,eval_add,eval_mul,eval_mul,south_zero,north_zero ha,
    (scored_needle _).1,(scored_two _).1]
  exact normalized_fst a (c.card,c)

lemma shade_difference (ha : a < 0) (hc : 0<c.card) :
    (shadeDiff a c).fst = if c.card=1 then -(residue a c)/a else 0 := by
  have e : shadeBase a * shadeDiff a c =
      (X^c.card * (2*shadePart a (north a) c - 1*shadePart a (south a) c)).coeff 1 := by
    rw [shadeDiff,shadeLow,mul_sub,←(shade_scored ha 2 (north a) hc).2.2,
      ←(shade_scored ha 1 (south a) hc).2.2,←coeff_sub,shade_rule,shade_rule,
      add_sub_add_right_eq_sub,mul_sub]
  have f := congrArg TrivSqZeroExt.fst e
  rw [TrivSqZeroExt.fst_mul,shadeBase_fst,coeff_X_pow_mul'] at f
  by_cases h : c.card=1
  · rw [ite_eq_left h]
    rw [ite_eq_left h.le,Nat.sub_eq_zero_of_le h.ge,coeff_zero_eq_eval_zero,
      eval_sub,eval_mul,eval_mul,eval_one,TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_one,
      show eval 0 (2:TracePoly) = 2 by simp,two_fst,
      shade_part_fst ha,shade_part_fst ha,h] at f
    rw [eq_div_iff ha.ne]
    linear_combination f
  rw [ite_eq_right h]
  rw [ite_eq_right (by omega),TrivSqZeroExt.fst_zero] at f
  exact (mul_eq_zero.mp f).resolve_left ha.ne

end D7.State
