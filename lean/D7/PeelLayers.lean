import D7.PeelCount

/-!
# The two lowest relevant layers

The component polynomials use the unsigned cut table. When a zero child
is incident with the unique zero edge, its isolated terminals are kept
inside the two-term correction; only the other side's isolated terminals
give a common power of x₁.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.Palette

def edgeCut (RC DC RL DL : PolyU) : PolyU := RC * DL + DC * RL - x₁ * DC * DL

def centreEdge (s t : Trunk.Side) : PolyU :=
  edgeCut (withRoot s) (withoutRoot s) (withRoot t) (withoutRoot t)

def childEdge (s t : Trunk.Side) (p : ℕ) : PolyU :=
  edgeCut (withPair s t) (withoutRoot s * withRoot t) (U (childStar p)) (x₁^p)

def positiveForest (s t : Trunk.Side) : PolyU :=
  if leaves s = 0 then withoutRoot s * (extras t * withRoot t)
  else if leaves t = 0 then withoutRoot t * (extras s * withRoot s)
  else extras s * extras t * withPair s t

lemma at_power (n : ℕ) (f : R) : (X^n * f).coeff n = start f := by
  have h := coeff_X_pow_mul f n 0
  rw [zero_add, coeff_zero_eq_eval_zero] at h
  exact h

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

lemma hidden_vanish {s : Trunk.Side} (hs : leaves s ≠ 0) : hidden w s = 0 := by
  rw [hidden, centre_vanish w hs, mul_zero]

lemma hidden_simple {s : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0) :
    start (hidden w s) = probe w (withoutRoot s) := by
  rw [hidden, hm, Multiset.card_zero, pow_zero, one_mul, start_side_none w hs, zeroProduct, hm]
  simp

lemma trace_simple {s : Trunk.Side} (hm : widths s = 0) :
    start (lone w s) = probe w (withRoot s) := by
  rw [lone, start_side_trace, extras, hm]
  simp

lemma both_positive {s t : Trunk.Side} (hs : leaves s ≠ 0) (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 + 1 := by
    simp only [positiveCount,sideCost,hs,ht,ite_false]
    omega
  rw [peel_factor,residual, hidden_vanish w hs, hidden_vanish w ht]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  rw [← mul_assoc, ← pow_succ, e, at_power, joint_probe, positiveForest,
      ite_eq_right hs, ite_eq_right ht]

lemma one_zero {s t : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0)
    (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 := by
    simp [positiveCount,sideCost,hs,ht,add_assoc]
  rw [peel_factor,e,at_power,residual,hidden_vanish w ht,positiveForest,ite_eq_left hs]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,map_zero,
    hidden_simple w hs hm,lone, start_side_trace]
  ring

lemma centres_layer {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0)
    (hm : widths s = 0) (hn : widths t = 0) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (centreEdge s t) := by
  have e : positiveCount s t = belowCost s + belowCost t := by
    simp [positiveCount,sideCost,hs,ht]
  rw [peel_factor,e,at_power,residual,centreEdge,edgeCut]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,hidden_simple w hs hm,
    hidden_simple w ht hn,trace_simple w hm,trace_simple w hn,probe_one]
  ring

lemma child_layer {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0)
    (hm : widths s = {p}) (ht : leaves t ≠ 0) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (extras t * childEdge s t p) := by
  have e : positiveCount s t = belowCost s + belowCost t + 1 := by
    simp [positiveCount,sideCost,hs,ht,add_assoc]
  have residual_eq : residual w s t =
      X * (joint w s t + qa w none * sideW w s none * lone w t) := by
    rw [residual,hidden_vanish w ht,hidden,hm,Multiset.card_singleton,pow_one]
    ring
  rw [peel_factor,residual_eq,← mul_assoc,← pow_succ,e,at_power,map_add,joint_probe,
      map_mul start,map_mul start,start_side_none w hs,lone,start_side_trace,childEdge,edgeCut]
  have a : extras s = x₁^p := by simp [extras,hm]
  have b : zeroProduct s = correction p := by simp [zeroProduct,hm]
  rw [a,b,correction]
  simp only [qa,map_add,map_mul,start_X,start_C,map_sub,map_one,probe_one]
  ring

end D7.Zero
