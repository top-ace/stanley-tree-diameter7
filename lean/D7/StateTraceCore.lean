import D7.StateArcActive

/-!
# A polynomial comparison over arbitrary coefficient rings

The perturbation used to remove the original leaves has a monic
common factor. Its regularity holds even with nilpotent coefficients.
We use a dual coefficient to vary the two terminal parameters while
keeping the deformation variable polynomial.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

theorem core_comm (m : Match s t u w) {R : Type} [CommRing R]
    (x v y z g : R) (he : y*(1+v)+g = z*(1+x+g)) :
    scaledCore (n:=2) x v y z g s t = scaledCore (n:=2) x v y z g u w := by
  have e := fiber_identity x v y z g m.cuts he
  rw [leaves_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts] at e
  have hn : (C (1+x+g) + X).Monic := by rw [add_comm]; exact monic_X_add_C _
  have k := (mul_cancel_left_mem_nonZeroDivisors (hn.pow _).mem_nonZeroDivisors).mp e
  exact ((fiber_zero (n:=2) x v y z g (s:=s) (t:=t)).symm.trans
    (congrArg (eval 0) k)).trans (fiber_zero (n:=2) x v y z g u w)

abbrev TracePoly := Polynomial Jet
def needle (a : Jet) : TracePoly := C a * X - 1

def needleTerm (a : Jet) : ℕ → TracePoly
  | 0 => C a
  | i+1 => needleTerm a i * (1+X)-1

def needleRow (a : Jet) (c : Row) := (c.map (needleTerm a)).prod
def needleGas (a b : Jet) := C (2*b)-C a*(1+X)

variable (a b : Jet)

lemma needle_rule :
    2*(1+needle b)+needleGas a b = (1+X)*(1+needle a+needleGas a b) := by
  simp only [needleGas,needle,map_mul,map_ofNat]
  ring

lemma needle_term (i : ℕ) : 1+needle a*(1+X)^i = X*needleTerm a i := by
  induction i with
  | zero => simp [needle,needleTerm]
  | succ i ih =>
    rw [pow_succ,needleTerm]
    linear_combination (1+X)*ih

lemma needle_row (c : Row) :
    terminalProd (needle a) (1+X) c = X^c.card*needleRow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,needleRow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      needle_term,ih,Multiset.card_cons,pow_succ]
    simp only [needleRow,Multiset.map_cons,Multiset.prod_cons]
    ring

def testLit (w : Jet) (j : Tag) :=
  needleRow a j.2 + needle w * 2^j.2.card * (1+X)^j.1 * needleRow b j.2

def testDark (k : TracePoly) (w : Jet) (c : Row) :=
  darkTerm (needle a) (needle b) 2 (1+X) (needleGas a b) k (needle w) c

def testOrdinary (k : TracePoly) (w : Jet) (s : Side) :=
  needleRow w (direct s) * ((positive s).map (testLit a b w)).prod *
    ((zeroRows s).map (testDark a b k w)).prod

def testLow (s : Side) := testOrdinary a b 1 a s
def testHigh (s : Side) :=
  2^effective s * (1+X)^Trunk.leaves s * testOrdinary a b 2 b s
def testSum (w : Jet) (s : Side) := testLow a b s + needle w * testHigh a b s

def testTotal (s t : Side) :=
  testLow a b s * testSum a b a t + needle a * testHigh a b s * testSum a b b t

lemma test_lit_reduce (w : Jet) (j : Tag) :
    litTerm (needle a) (needle b) 2 (1+X) (needle w) j = X^j.2.card * testLit a b w j := by
  rw [litTerm,needle_row,needle_row,testLit]
  ring

lemma test_reduce (k : TracePoly) (w : Jet) (s : Side) :
    ordinaryTerm (needle a) (needle b) 2 (1+X) (needleGas a b) k (needle w) s =
      X^litCount s * testOrdinary a b k w s := by
  rw [ordinaryTerm,needle_row,funext (test_lit_reduce a b w),Multiset.prod_map_mul,
    product_powers (positive s) (X : TracePoly) (fun j => j.2.card),testOrdinary,litCount,pow_add]
  unfold testDark
  ring

lemma test_tree (h : bothLit s t) :
    scaledCore (n:=2) (needle a) (needle b) 2 (1+X) (needleGas a b) s t =
      X^(litCount s+litCount t) * (C (2:Jet) * testTotal a b s t) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,testTotal,testSum,testSum,
    testLow,testLow,testHigh,testHigh,pow_add,map_ofNat]
  simp only [leftState,rightState,test_reduce]
  ring

theorem test_eq (m : Match s t u w) (h : bothLit s t) :
    testTotal a b s t = testTotal a b u w := by
  have eq := core_comm (R:=TracePoly) m (needle a) (needle b) 2 (1+X) (needleGas a b) (needle_rule a b)
  rw [test_tree a b h,test_tree a b ((recognize m).mp h),lit_count_eq m h] at eq
  have hn : IsUnit (2:Jet) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <|
    isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)
  exact (hn.map C).mul_left_cancel
    ((mul_cancel_left_mem_nonZeroDivisors (monic_X_pow _).mem_nonZeroDivisors).mp eq)

end D7.State
