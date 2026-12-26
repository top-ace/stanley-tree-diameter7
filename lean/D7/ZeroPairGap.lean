import D7.ZeroPairJoin

/-!
# The transverse slope equation at unequal centre degrees

Only the derivatives of the two third entries change. The derivative
of the parameter g cancels, since the constant entries were already
matched by the neighbour type lists.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def openJet (a b c r d : ℚ) : Vector3 Jet := ![fixed a,flow b r,flow c d]

def joinJet (x y : ℚ) (g : Jet) (a b c r d e f k l h : ℚ) :=
  joined (fixed x) (flow x 1) (fixed y) g (openJet a b c r d) (openJet e f k l h)

lemma join_difference (x y : ℚ) (g : Jet) (a b c r d e f k l h d' h' : ℚ)
    (eq : d+h=d'+h')
    (he : joinJet x y g a b c r d e f k l h = joinJet x y g a b c r d' e f k l h') :
    g.fst * (c*(y*e+x*f)-k*(y*a+x*b)) * (d-d') = 0 := by
  have q := congrArg TrivSqZeroExt.snd he
  simp [joinJet,openJet,joined,vertex,transfer,Fin.sum_univ_three,fixed_fst,fixed_snd,
    flow_fst,flow_snd] at q
  linear_combination q-g.fst*(k*(y*a+x*b)-(y+x)*c*k)*eq

lemma varied_constant (x z : ℚ) (m : ℕ) :
    (variedG x z m).fst = (z^m-z)*(1+x)*(z-1)⁻¹ := by
  rw [variedG,_root_.map_mul,_root_.map_sub,_root_.map_mul,_root_.map_mul,
    _root_.map_add,_root_.map_add,transverse_C,transverse_C,transverse_C,transverse_C,transverse_v]
  simp only [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_one,_root_.map_one,fixed_fst,flow_fst]
  ring

lemma entries_as_open (x z : ℚ) (m : ℕ) (s : Trunk.Side) :
    halfEntries x z m s = openJet (massOfTypes x z m 1 s)
      ((z^m)^degree s*massOfTypes x z m 1 s) (massOfTypes x z m (z^m) s)
      (rootShares x z m s) (scoreGap x z m s) := rfl

variable {s t u v : Trunk.Side} (x z : ℚ) (m : ℕ)

lemma score_gap_eq (hx : 0<x) (hz : 0<z) (hn : z≠1) (hy : z^m ≠ z)
    (e : EdgePair s t u v) (o : Oriented s t u v) :
    weightGap x z m s t * (scoreGap x z m s-scoreGap x z m u) = 0 := by
  have h := o.good e.compare
  have k := varied_pair_eq x z m hx hz hn e h
  have d : scoreGap x z m s + scoreGap x z m t = scoreGap x z m u + scoreGap x z m v := by
    simp only [scoreGap]
    linear_combination joint_response x z m h (z^m)-joint_response x z m h 1
  have hn' : (variedG x z m).fst ≠ 0 := by
    rw [varied_constant]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hy) (by positivity))
      (inv_ne_zero (sub_ne_zero.mpr hn))
  simp only [variedPair,entries_as_open,massOfTypes,rootShares,←o.first.1,←o.second.1,
    ←o.headA,←o.headB] at k
  have q := join_difference x (z^m) (variedG x z m)
    (massOfTypes x z m 1 s) ((z^m)^degree s * massOfTypes x z m 1 s)
    (massOfTypes x z m (z^m) s) (rootShares x z m s) _
    (massOfTypes x z m 1 t) ((z^m)^degree t * massOfTypes x z m 1 t)
    (massOfTypes x z m (z^m) t) (rootShares x z m t) _ _ _ d k
  rw [mul_assoc] at q
  have f := (mul_eq_zero.mp q).resolve_left hn'
  unfold weightGap
  linear_combination f

end D7.Zero
