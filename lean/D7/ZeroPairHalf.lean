import D7.ZeroPairShift

/-!
# The three transverse entries of a half with no zero child

Factor a common terminal product and a common ordinary slope from all
three entries. Only the third entry then contains the difference of the
two terminal edge responses.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable (x z : ℚ) (m : ℕ)

def scoreGap (s : Trunk.Side) := sideResponseSum x z m (z^m) s - sideResponseSum x z m 1 s

def halfScale (s : Trunk.Side) := flow (childMass x z s) (sideResponseSum x z m 1 s)

def halfEntries (s : Trunk.Side) : Vector3 Jet :=
  ![fixed (massOfTypes x z m 1 s),
    flow ((z^m)^degree s * massOfTypes x z m 1 s) (rootShares x z m s),
    flow (massOfTypes x z m (z^m) s) (scoreGap x z m s)]

def ordinaryShift (p : ℚ) (s : Trunk.Side) :=
  ((Deck.bright s).map (litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x p))).prod

def thirdShift (s : Trunk.Side) :=
  ((Deck.bright s).map (thirdChild (fixed x) (flow x 1) (fixed (z^m)) (fixed z))).prod

lemma ordinary_shift (hx : 0<x) (hz : 0<z) (p : ℚ) (s : Trunk.Side) :
    ordinaryShift x z m p s =
      flow (massOfTypes x z m 1 s * childMass x z s)
        (sideResponseSum x z m 1 s + rootShares x z m s * p) := by
  rw [ordinaryShift,funext (fun j => ordinary_branch_shift x z m hx hz j p),flow_prod,
    mass_by_branch,Multiset.sum_map_add,Multiset.sum_map_mul_right,root_by_branch,
    sideResponseSum,response_by_branch]

lemma third_shift (hx : 0<x) (hz : 0<z) (s : Trunk.Side) :
    thirdShift x z m s =
      flow (massOfTypes x z m (z^m) s * childMass x z s) (sideResponseSum x z m (z^m) s) := by
  rw [thirdShift,funext (third_branch_shift x z m hx hz),flow_prod,mass_by_branch,
    sideResponseSum,response_by_branch]

variable {s : Trunk.Side}

lemma all_bright (h : Seat.Isolated s) : ∀ b ∈ s, Trunk.label b ≠ 0 :=
  bright_neighbours h.1 (by simp [widths,h.2])

lemma bright_complete (h : Seat.Isolated s) : Deck.bright s = s.map tag :=
  congrArg (Multiset.map tag) (Multiset.filter_eq_self.mpr (all_bright h))

lemma all_active (h : Seat.Isolated s) : Trunk.degree s=s.card :=
  Pure.card_full h.1

lemma shifted_inputs (g : Jet) (h : Seat.Isolated s) :
    let U := upperThree (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s
    U 0 = ordinaryShift x z m 0 s ∧
    U 1 = fixed ((z^m)^Trunk.degree s) * ordinaryShift x z m 1 s ∧
    U 2 = thirdShift x z m s := by
  simp only [ordinaryShift,thirdShift,bright_complete h,Multiset.map_map,upperThree]
  have e : s.map (fun b => message (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g 2 b 1) =
      s.map (fun b => fixed (z^m) *
        litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x 1) (tag b)) :=
    Multiset.map_congr rfl (fun b hb => (lit_limb _ _ _ _ _ (all_bright h b hb)).2)
  refine ⟨congrArg Multiset.prod (Multiset.map_congr rfl
    (fun b hb => (lit_limb _ _ _ _ _ (all_bright h b hb)).1)),?_,
    congrArg Multiset.prod (Multiset.map_congr rfl
      (fun b hb => third_message _ _ _ _ _ (all_bright h b hb)))⟩
  refine (congrArg Multiset.prod e).trans ?_
  rw [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,fixed_pow,
    all_active h]
  rfl

lemma scaled_entries (hx : 0<x) (hz : 0<z) (g : Jet) (h : Seat.Isolated s) :
    upperThree (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s =
      fun i => halfScale x z m s * halfEntries x z m s i := by
  obtain ⟨a,b,c⟩ := shifted_inputs x z m g h
  funext i
  rcases states i with rfl|rfl|rfl
  · rw [a,ordinary_shift x z m hx hz]
    simp [halfScale,halfEntries,fixed,flow_mul,mul_comm]
  · rw [b,ordinary_shift x z m hx hz]
    simp [halfScale,halfEntries,fixed,flow_mul,mul_comm,mul_left_comm,add_comm]
  rw [c,third_shift x z m hx hz]
  simp [halfScale,halfEntries,scoreGap,flow_mul,mul_comm]

end D7.Zero
