import D7.ZeroPairHalf

/-!
# Separating the two side slopes

The pooled table fixes the sum of the two responses in each state.
The difference of the transverse variations is therefore the change
on one side times the difference of its two conditional weights.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def variedG : Jet :=
  transverse ((C (z^m)*(1+C x*(1+X))-C z*(1+C x))*C ((z-1)⁻¹))

def variedPair (g : Jet) (s t : Trunk.Side) :=
  joined (fixed x) (flow x 1) (fixed (z^m)) g (halfEntries x z m s) (halfEntries x z m t)

def weightGap (s t : Trunk.Side) :=
  massOfTypes x z m (z^m) s * (z^m + x*(z^m)^degree t) * massOfTypes x z m 1 t -
  massOfTypes x z m (z^m) t * (z^m + x*(z^m)^degree s) * massOfTypes x z m 1 s

variable {s t u v : Trunk.Side}

lemma actual_varied (e : Trunk.Match s t u v) (hz : z≠1) :
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (variedG x z m) s t =
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (variedG x z m) u v := by
  let g := (C (z^m)*(1+C x*(1+X))-C z*(1+C x))*C ((z-1)⁻¹)
  have he : C (z^m)*(1+C x*(1+X))+g = C z*(1+C x+g) := by
    have h := congrArg (C : ℚ →+* R) (mul_inv_cancel₀ (sub_ne_zero.mpr hz))
    rw [map_mul,map_sub,map_one] at h
    unfold g
    linear_combination -(C (z^m)*(1+C x*(1+X))-C z*(1+C x))*h
  have k := congrArg transverse (e.core _ _ _ _ _ he)
  rw [map_scaledCore transverse _ _ _ _ g (n:=2) s t,
    map_scaledCore transverse _ _ _ _ g (n:=2) u v,transverse_C,transverse_C,transverse_C,
    transverse_v] at k
  exact k

lemma entries_product (hx : 0<x) (hz : 0<z) (g : Jet)
    (a : Seat.Isolated s) (b : Seat.Isolated t) :
    scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s t =
      (halfScale x z m s * halfScale x z m t) * variedPair x z m g s t := by
  change joined _ _ _ _ (upperThree _ _ _ _ _ s) (upperThree _ _ _ _ _ t) = _
  rw [scaled_entries x z m hx hz g a,scaled_entries x z m hx hz g b,variedPair,joined,joined,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [transfer_scale]
  ring

lemma joint_mass (s t : Trunk.Side) :
    childMass x z s * childMass x z t =
      terminalProd x z ((Deck.edges (Deck.bright s + Deck.bright t)).map Prod.snd) := by
  rw [record_tips,childMass,childMass,←packet_terminals,Multiset.map_add,Multiset.prod_add]

lemma joint_response (h : BrightGood s t u v) (w : ℚ) :
    sideResponseSum x z m w s + sideResponseSum x z m w t =
    sideResponseSum x z m w u + sideResponseSum x z m w v := by
  rw [sideResponseSum,sideResponseSum,sideResponseSum,sideResponseSum,
    ←response_add,←response_add,←Deck.edges_add,←Deck.edges_add,h.2]

lemma joint_scale (h : BrightGood s t u v) :
    halfScale x z m s * halfScale x z m t = halfScale x z m u * halfScale x z m v := by
  rw [halfScale,halfScale,halfScale,halfScale,flow_mul,flow_mul,
    joint_response x z m h,joint_mass,joint_mass,h.2]

lemma varied_pair_eq (hx : 0<x) (hz : 0<z) (hn : z≠1) (e : EdgePair s t u v)
    (h : BrightGood s t u v) :
    variedPair x z m (variedG x z m) s t = variedPair x z m (variedG x z m) u v := by
  have k := actual_varied x z m e.compare hn
  rw [entries_product x z m hx hz _ ⟨e.left.1,width_empty e.free⟩ ⟨e.left.2,width_empty e.other⟩,
    entries_product x z m hx hz _ ⟨e.right.1,width_empty e.free'⟩ ⟨e.right.2,width_empty e.other'⟩,
    joint_scale x z m h] at k
  have p (a : Trunk.Side) : 0<childMass x z a :=
    rational_prod_pos _ _ (fun _ _ => terminal_positive x z hx hz _)
  apply flow_cancel _ k
  rw [TrivSqZeroExt.fst_mul,halfScale,halfScale,flow_fst,flow_fst]
  exact mul_ne_zero (p u).ne' (p v).ne'

end D7.Zero
