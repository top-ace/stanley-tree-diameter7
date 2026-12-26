import D7.StateEncoded

/-!
# Transverse weights on positive branches

Each terminal contributes an independent Bernoulli factor. The
derivatives when a parent is unselected or selected differ by the
chance of selection at the root of the branch.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (x z : ℚ) (m : ℕ)

def branchMass (j : Tag) :=
  (1+x*z^encodeType m (childType j)) * terminalProd x z j.2

def sideMass (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map (branchMass x z m)).prod

lemma terminal_fixed (c : Row) :
    terminalProd (fixed x) (fixed z) c = flow (terminalProd x z c) 0 := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,flow_one]
  | cons i c ih =>
    have h : 1+fixed x * fixed z ^ i = fixed (1+x*z^i) := by
      rw [fixed_pow,fixed_mul,←fixed_one,fixed_add]
    simp only [terminalProd,Multiset.map_cons,Multiset.prod_cons] at ih ⊢
    rw [h,ih,fixed,flow_mul,zero_add]

variable {x z}

lemma terminal_shift (hx : 0 < x) (hz : 0 < z) (c : Row) :
    terminalProd (flow x 1) (fixed z) c = flow (terminalProd x z c) (chanceSum x z c) := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,chanceSum,flow_one]
  | cons i c ih =>
    have h : 1 + flow x 1 * fixed z ^ i = flow (1+x*z^i) (chance x z i) := by
      have hi : 1+x*z^i ≠ 0 := by positivity
      rw [fixed_pow,fixed,flow_mul,←flow_one,add_zero]
      simpa [chance] using flow_add 1 (x*z^i) 0 1 hi
    simp only [terminalProd,chanceSum,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons] at ih ⊢
    rw [h,ih,flow_mul]

lemma branch_shift (hx : 0 < x) (hz : 0 < z) (j : Tag) (a : ℚ) :
    litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x a) j =
      flow (branchMass x z m j) (insideScore x z m j + branchChance x z m j * a) := by
  let d := encodeType m (childType j)
  have he : (z^m)^j.2.card * z^j.1 = z^d := encode_power z m (childType j)
  have hn : 1+x*z^d ≠ 0 := by positivity
  rw [litTerm,terminal_fixed,terminal_shift hx hz,fixed_pow,fixed_pow,fixed]
  rw [fixed,flow_mul,flow_mul,flow_mul,add_zero,add_zero,mul_assoc x,he]
  rw [show a+chanceSum x z j.2 = 0+(a+chanceSum x z j.2) by ring,flow_add _ _ _ _ hn]
  unfold branchMass insideScore branchChance chance d
  congr 1
  ring

lemma side_pos (hx : 0 < x) (hz : 0 < z) (s : Side) : 0 < sideMass x z m s := by
  have h (c : Row) : 0 < terminalProd x z c := rational_prod_pos _ _ (by intros; positivity)
  exact mul_pos (h _) (rational_prod_pos _ _ fun _ _ => mul_pos (by positivity) (h _))

lemma side_shift (hx : 0 < x) (hz : 0 < z) (s : Side) (a : ℚ) :
    ((positive s).map (litTerm (fixed x) (flow x 1) (fixed (z^m)) (fixed z) (flow x a))).prod =
      flow ((positive s).map (branchMass x z m)).prod
        (firstCost x z m s + ((positive s).map (branchChance x z m)).sum * a) := by
  rw [funext (fun j => branch_shift m hx hz j a),flow_prod,Multiset.sum_map_add,
    Multiset.sum_map_mul_right,firstCost]

def weightedPair (z : ℚ) (m : ℕ) (s : Side) (L R : Jet) (x : ℚ) : Prop :=
  L = flow (sideMass x z m s) (firstCost x z m s) ∧
  R = flow (z^encodeType m (centreType s) * sideMass x z m s)
    (firstCost x z m s+secondCost x z m s)

lemma free_shift (hx : 0 < x) (hz : 0 < z) {s : Side} (hs : freeSide s) (g : Jet) :
    weightedPair z m s (leftState (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s)
      (rightState (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s) x := by
  have he : (z^m)^effective s * z^Trunk.leaves s = z^encodeType m (centreType s) := by
    rw [free_degree hs]
    exact encode_power z m (centreType s)
  simp only [weightedPair,leftState,rightState,ordinaryTerm,hs.2,Multiset.map_zero,
    Multiset.prod_zero,mul_one]
  constructor
  · have h := side_shift m hx hz s 0
    rw [←show fixed x = flow x 0 from rfl] at h
    rw [terminal_fixed,h,flow_mul,mul_zero,add_zero,zero_add,sideMass]
  rw [terminal_shift hx hz,side_shift m hx hz s 1,fixed_pow,fixed_pow,fixed_mul,
    he,fixed,flow_mul,flow_mul,zero_add,mul_one,sideMass,secondCost]
  congr 1
  ring

end D7.State

