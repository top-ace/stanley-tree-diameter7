import D7.ZeroVisible

/-!
# Reconstruction of the weighted zero forest

The three shapes arise by intersecting an induced double star with its
zero vertices. At Y = g = 1 a forest of order n and matching number ν
in this class takes the value 2^(n-ν), so the equality needed to separate
the three cases follows directly from the weighted polynomial.
-/

noncomputable section
open Polynomial
namespace D7.Zero

inductive Forest where
  | independent (I : Weights)
  | single (I : Weights) (a : ℕ) (M : Weights)
  | paired (a b : ℕ) (M N : Weights)

def weights : Forest → Weights
  | .independent I => I
  | .single I a M => I + (a ::ₘ M)
  | .paired a b M N => bothWeights a b M N

def code : Forest → B
  | .independent I => P I
  | .single I a M => P I * star a M
  | .paired a b M N => double a b M N

def regular (W : Weights) : Forest → Prop
  | .independent I => Positive I
  | .single I a M => Positive I ∧ StarSide a M
  | .paired a b M N => StarSide a M ∧ StarSide b N ∧ Visible W a b M N

/-- Normal forms up to the two possible endpoint exchanges. -/
def same : Forest → Forest → Prop
  | .independent I, .independent J => I=J
  | .single I a M, .single J b N => I=J ∧ ((a=b ∧ M=N) ∨ (M={b} ∧ N={a}))
  | .paired a b M N, .paired c d U V => SameDouble a b M N c d U V
  | _, _ => False

def matching : Forest → ℕ
  | .independent _ => 0
  | .single _ _ _ => 1
  | .paired _ _ _ _ => 2

lemma P_at_one (M : Weights) : atPoint 1 1 (P M) = 2^M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [P_cons, map_mul, ih, Multiset.card_cons, pow_succ]
    simp [factor, mul_comm, one_add_one_eq_two]

lemma head_at_one (a : ℕ) {M : Weights} (hne : M ≠ 0) : eval 1 (head a M) = 0 := by
  induction M using Multiset.induction_on with
  | empty => contradiction
  | cons p M _ => simp [head]

lemma code_at_one {F : Forest} {W : Weights} (hF : regular W F) :
    atPoint 1 1 (code F) * 2^(matching F) = 2^(weights F).card := by
  cases F with
  | independent I => simp [code, P_at_one, matching, weights]
  | single I a M =>
    obtain ⟨_,ha⟩ := hF
    simp only [code, star, matching, weights, map_add, map_mul, atPoint_C, atPoint_X,
      head_at_one a ha.nonempty, P_at_one, Multiset.card_add, Multiset.card_cons, pow_add]
    ring
  | paired a b M N =>
    obtain ⟨ha,hb,_⟩ := hF
    simp only [code, double, matching, weights, map_add, map_sub, map_mul, atPoint_C, atPoint_X,
      head_at_one a ha.nonempty, head_at_one b hb.nonempty, P_at_one, both_card, pow_add]
    ring

theorem matching_eq {F G : Forest} {W W' : Weights} (hF : regular W F) (hG : regular W' G)
    (pool : weights F = weights G) (h : code F = code G) : matching F = matching G := by
  have e := code_at_one hF
  rw [pool,h, ← code_at_one hG] at e
  have ne : atPoint 1 1 (code G) ≠ 0 := by
    intro hz
    have u := code_at_one hG
    rw [hz,zero_mul] at u
    exact pow_ne_zero _ (by norm_num : (2:ℚ) ≠ 0) u.symm
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective (mul_left_cancel₀ ne e)

/-- The zero weights, the visible branching weights and the polynomial
determine every incidence of the forest up to a weight-preserving relabelling. -/
theorem forest_recover {F G : Forest} {W : Weights} (hF : regular W F) (hG : regular W G)
    (pool : weights F = weights G) (h : code F = code G) : same F G := by
  have he := matching_eq hF hG pool h
  cases F <;> cases G <;> simp only [matching] at he <;> try contradiction
  · exact pool
  · obtain ⟨_,am⟩ := hF
    obtain ⟨_,bn⟩ := hG
    exact single_recover am.pos bn.pos am.leaves bn.leaves am.nonempty bn.nonempty pool h
  · obtain ⟨am,bn,left⟩ := hF
    obtain ⟨cu,dv,right⟩ := hG
    exact double_visible am bn cu dv left right pool h

end D7.Zero
