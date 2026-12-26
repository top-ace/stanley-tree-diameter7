import D7.ZeroIncidence

/-!
# Clearing the pole of a star with no isolated vertices

Only the first side is allowed to have zero children. If both centres
are zero the second centre is itself one leaf of the star, contributing
one additional pole. The identity uses only nonzero rational parameters;
polynomial identity then permits evaluation at zero.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def spokeWeights (s t : Trunk.Side) : Weights :=
  if leaves t = 0 then degree t ::ₘ widths s else widths s

def ordinaryJoin (s t : Trunk.Side) :=
  2 * (clearSide s 0 + clearSide s 1) * (clearSide t 0 + clearSide t 1)

def extraJoin (s t : Trunk.Side) :=
  poleFactor * (2 * clearSide s 0 + clearSide s 1) * clearSide t 2

def lastJoin (s t : Trunk.Side) :=
  poleFactor * clearSide s 2 * (2 * clearSide t 0 + clearSide t 1 - 3 * clearSide t 2)

def poleTest (s t : Trunk.Side) : R :=
  (if leaves t = 0 then X * ordinaryJoin s t + extraJoin s t else ordinaryJoin s t) +
    X^((spokeWeights s t).card-1) * lastJoin s t

def measured (r : ℚ) (s t : Trunk.Side) :=
  State.scaledCore (n:=2) 1 1 2 (1+r) (pole r) s t

lemma measured_formula (r : ℚ) (s t : Trunk.Side) :
    measured r s t = 2 * (atSide r s 0 + atSide r s 1) * (atSide r t 0 + atSide r t 1) +
      pole r * (2 * atSide r s 0 + atSide r s 1) * atSide r t 2 +
      pole r * atSide r s 2 * (2 * atSide r t 0 + atSide r t 1 - 3 * atSide r t 2) := by
  change State.joined 1 1 2 (pole r) (atSide r s) (atSide r t) = _
  simp [State.joined, State.vertex, State.transfer, Fin.sum_univ_three]
  ring

lemma eval_clear_entries {r : ℚ} (hr : r ≠ 0) (s : Trunk.Side) :
    eval r (clearSide s 0) = r^(widths s).card * atSide r s 0 ∧
    eval r (clearSide s 1) = r^(widths s).card * atSide r s 1 ∧
    eval r (clearSide s 2) = atSide r s 2 := by
  simp [eval_side hr]

lemma eval_last_join {r : ℚ} (hr : r ≠ 0) {s t : Trunk.Side} (hn : widths t = 0)
    {n : ℕ} (h : 0 < n) :
    eval r (X^(n-1) * lastJoin s t) =
      r^n * (pole r * atSide r s 2 * (2*atSide r t 0 + atSide r t 1 - 3*atSide r t 2)) := by
  obtain ⟨_,_,a⟩ := eval_clear_entries hr s
  obtain ⟨b,c,d⟩ := eval_clear_entries hr t
  have hp : eval r poleFactor = r * pole r := by simp [poleFactor,eval_mul,pole_rule hr]
  simp only [lastJoin,eval_mul,eval_pow,eval_X,eval_sub,eval_add,hp,a,b,c,d,hn,
    Multiset.card_zero,pow_zero,one_mul]
  have e : r^(n-1) * r = r^n := by rw [← pow_succ,Nat.sub_add_cancel h]
  norm_num
  rw [← e]
  ring

lemma eval_pole_test {r : ℚ} (hr : r ≠ 0) {s t : Trunk.Side} (hn : widths t = 0)
    (big : 2 ≤ (spokeWeights s t).card) :
    eval r (poleTest s t) = r^(spokeWeights s t).card * measured r s t := by
  rw [poleTest,eval_add,eval_last_join hr hn (by omega),measured_formula,mul_add]
  congr 1
  obtain ⟨a,b,_⟩ := eval_clear_entries hr s
  obtain ⟨c,d,e⟩ := eval_clear_entries hr t
  have hp : eval r poleFactor = r * pole r := by simp [poleFactor,eval_mul,pole_rule hr]
  by_cases ht : leaves t = 0
  · norm_num [ht,spokeWeights,ordinaryJoin,extraJoin,eval_mul,a,b,c,d,e,hp,hn,pow_succ]
    ring
  have hz : atSide r t 2 = 0 := State.no_third _ _ _ _ _ ht
  norm_num [ht,spokeWeights,ordinaryJoin,eval_mul,a,b,c,d,hn,hz]
  ring

lemma pole_test_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hn : widths t = 0) (hn' : widths v = 0)
    (big : 2 ≤ (spokeWeights s t).card) (eq : spokeWeights s t = spokeWeights u v) :
    poleTest s t = poleTest u v := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℚ)))
  intro r hr
  have ne : r ≠ 0 := hr.2
  have big' : 2 ≤ (spokeWeights u v).card := eq ▸ big
  change eval r (poleTest s t) = eval r (poleTest u v)
  rw [eval_pole_test ne hn big, eval_pole_test ne hn' big',eq,measured,measured,
      m.core 1 1 2 (1+r) (pole r) (pole_condition ne)]

lemma start_pole_test {s t : Trunk.Side} (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) = if leaves t = 0 then start (extraJoin s t)
      else start (ordinaryJoin s t) := by
  have h : (spokeWeights s t).card-1 ≠ 0 := by omega
  rw [poleTest]
  split <;> simp [zero_pow h]

end D7.Zero
