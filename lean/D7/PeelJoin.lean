import D7.PeelLeading

/-!
# Joining the two centres in the weighted substitution

The first term uses ordinary colours on both centres. The next two
terms use the extra colour once, and the negative term accounts for
both its occurrences after summing over the central edge.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def togetherW (S T : Option ι → R) : R :=
  ∑ i, C (w i) * (S (some i) * stepW w T (some i))

def joint (s t : Trunk.Side) := togetherW w (sideW w s) (sideW w t)

def lone (s : Trunk.Side) := traceW w (sideW w s)

def hidden (s : Trunk.Side) : R := X^(widths s).card * sideW w s none

def residual (s t : Trunk.Side) : R :=
  X * joint w s t + qa w none *
    (lone w s * hidden w t + hidden w s * lone w t -
       C (∑ i, w i) * hidden w s * hidden w t)

lemma joint_probe (s t : Trunk.Side) :
    start (joint w s t) = probe w (extras s * extras t * withPair s t) := by
  rw [joint,togetherW,map_sum,map_mul,map_mul,withPair,close_probe w
    (agree_graft w (open_root w s) (open_root w t)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,start_C,map_mul,start_side_some,stepW,map_sub,start_trace,
    map_mul,start_C,start_side_some,State.entry_graft,State.push,Pi.neg_apply]
  simp only [start_side_some, mul_left_comm (w _) (probe w (extras t)),
    ← Finset.mul_sum]
  ring

lemma central_sum (S T : Option ι → R) :
    (∑ i, qa w i * (S i * State.push (qa w) (qr w) T i)) =
      X * (X * togetherW w S T + qa w none *
        (traceW w S * T none + S none * traceW w T -
          C (∑ i, w i) * S none * T none)) := by
  rw [Fintype.sum_option, push_none]
  have e (i : ι) : qa w (some i) * (S (some i) * State.push (qa w) (qr w) T (some i)) =
      X^2 * (C (w i) * (S (some i) * stepW w T (some i))) +
      (X * qa w none * T none) * (C (w i) * S (some i)) := by
    simp only [push_some,qa]
    ring
  simp only [e,Finset.sum_add_distrib,← Finset.mul_sum,togetherW,traceW]
  ring

lemma table_trace (s : Trunk.Side) :
    traceW w (tableW w (centre (n:=2) s)) = X^(belowCost s) * lone w s := by
  rw [traceW, lone, traceW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [centre_some]
  ring

lemma table_hidden (s : Trunk.Side) :
    tableW w (centre (n:=2) s) none = X^(belowCost s) * hidden w s := by
  rw [centre_none,hidden,pow_add,mul_assoc]

lemma table_joint (s t : Trunk.Side) :
    togetherW w (tableW w (centre (n:=2) s)) (tableW w (centre (n:=2) t)) =
      X^(belowCost s) * X^(belowCost t) * joint w s t := by
  rw [joint,togetherW,togetherW,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [stepW, stepW, table_trace, centre_some, centre_some, lone]
  ring

/-- Exact factorization in the grading variable. -/
theorem peel_factor (s t : Trunk.Side) :
    test w s t = X^(belowCost s + belowCost t + 1) * residual w s t := by
  rw [test, State.evaluate_cutTable (n:=2) (qa w) (qr w) s t]
  change (∑ i, qa w i * (tableW w (centre (n:=2) s) i *
    State.push (qa w) (qr w) (tableW w (centre (n:=2) t)) i)) = _
  rw [central_sum, table_joint, table_trace, table_trace, table_hidden, table_hidden,
      residual, pow_succ, pow_add]
  ring

lemma joint_swap (s t : Trunk.Side) : joint w s t = joint w t s := by
  let S := sideW w s
  let T := sideW w t
  have e (S T : Option ι → R) : togetherW w S T =
      traceW w S * traceW w T - ∑ i, C (w i)^2 * S (some i) * T (some i) := by
    rw [togetherW,traceW,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [stepW]
    ring
  change togetherW w S T = togetherW w T S
  rw [e, e, mul_comm (traceW w S)]
  congr 1
  apply Finset.sum_congr rfl
  intro _ _
  ring

lemma test_swap (s t : Trunk.Side) : test w s t = test w t s := by
  rw [peel_factor, peel_factor, add_comm (belowCost s), residual, residual, joint_swap w s t]
  ring

end D7.Zero
