import D7.ZeroIncMass

/-!
# Strict loss at an additional zero centre

The extra-colour entry at a positive child of weight p carries the
factor 2+2^p instead of (3/2)(1+2^p). Equality is possible only for a
terminal. A live side without zero children has a nonterminal child,
giving a strict product inequality.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma third_branch {b : Limb} (hl : label b ≠ 0) :
    0 < start (clearBranch b 2) ∧
    start (clearBranch b 2) ≤ (3/2) * limbMass b ∧
    (row b ≠ 0 → start (clearBranch b 2) < (3/2) * limbMass b) := by
  rw [(branch_lit hl).2.2,limbMass,ite_eq_right hl]
  have h : 1 ≤ (2:ℚ)^(row b).card := one_le_pow₀ (by norm_num)
  constructor
  · positivity
  rw [mul_left_comm (3/2:ℚ)]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro ne
  have e : 1 < (2:ℚ)^(row b).card := one_lt_pow₀ (by norm_num) (mt Multiset.card_eq_zero.mp ne)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

def thirdCap (s : Trunk.Side) := (3/2:ℚ)^degree s * lowerMass s

lemma cap_cons {b : Limb} (hb : b ≠ 0) (s : Trunk.Side) :
    thirdCap (b ::ₘ s) = (3/2) * limbMass b * thirdCap s := by
  simp [thirdCap,degree,active,hb,lowerMass,pow_succ]
  ring

lemma third_bound {s : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0) :
    0 < start (clearSide s 2) ∧
    start (clearSide s 2) ≤ thirdCap s ∧
    (Alive s → start (clearSide s 2) < thirdCap s) := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,thirdCap,lowerMass,degree,active,Alive,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    have hl : label b ≠ 0 := by
      intro h
      simp [widths_cons,hb,h] at hm
    have hm' : widths s = 0 := by simpa [widths_cons,hl] using hm
    obtain ⟨p,le,lt⟩ := ih hs' hm'
    obtain ⟨q,le',lt'⟩ := third_branch hl
    have e : start (clearSide (b ::ₘ s) 2) =
        start (clearBranch b 2) * start (clearSide s 2) := by simp [clearSide]
    rw [e,cap_cons hb]
    have pos := q.trans_le le'
    refine ⟨mul_pos q p, mul_le_mul le' le p.le pos.le,?_⟩
    intro live
    by_cases hr : row b = 0
    · have h : Alive s := by simpa [Alive,children,hr] using live
      exact (mul_le_mul_of_nonneg_right le' p.le).trans_lt (mul_lt_mul_of_pos_left (lt h) pos)
    exact (mul_lt_mul_of_pos_right (lt' hr) p).trans_le (mul_le_mul_of_nonneg_left le pos.le)

def benchmark (d : ℕ) (M : Weights) (mass : ℚ) : ℚ :=
  2*(1 + 2^d / 2^M.card) * boosts M * mass

lemma one_centre_value {s t : Trunk.Side}
    (hs : leaves s = 0) (ht : leaves t ≠ 0) (hn : widths t = 0)
    (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) = benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) := by
  have e : (2:ℚ)^degree s / 2^(spokeWeights s t).card = 2^(posStars s).card := by
    rw [spokeWeights,ite_eq_right ht,active_count,pow_add]
    field_simp
  have d : (posStars t).card = degree t := by rw [active_count,hn,Multiset.card_zero,add_zero]
  rw [start_pole_test big,ite_eq_right ht,benchmark,e,spokeWeights,ite_eq_right ht]
  obtain ⟨a,b⟩ := ordinary_entries s
  obtain ⟨c,f⟩ := ordinary_entries t
  have k : boosts (widths t) = 1 := by simp [hn,boosts]
  simp only [ordinaryJoin,map_mul,map_add,start_two,b,f,a,c,k,d,sideMass,
    ite_eq_left hs,ite_eq_right ht]
  ring

lemma two_centre_value {s t : Trunk.Side}
    (hs : leaves s = 0) (ht : leaves t = 0) (hn : widths t = 0)
    (live : Alive t) (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) < benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) := by
  have e : (2:ℚ)^degree s / 2^(spokeWeights s t).card = 2^(posStars s).card / 2 := by
    rw [spokeWeights,ite_eq_left ht,Multiset.card_cons,active_count,pow_add,pow_succ]
    field_simp
  have mass : benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) =
      2 * (2 + 2^(posStars s).card) * (lowerMass s * boosts (widths s)) * thirdCap t := by
    rw [benchmark,e]
    simp only [spokeWeights,ite_eq_left ht,boosts,Multiset.map_cons,Multiset.prod_cons,
      sideMass,ite_eq_left hs,thirdCap,boost]
    ring
  rw [mass,start_pole_test big,ite_eq_left ht,extraJoin,map_mul,map_mul,
      map_add,map_mul,(ordinary_entries s).2,(ordinary_entries s).1,start_two]
  have pf : start poleFactor = 2 := by simp [poleFactor]
  rw [pf,← add_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_left ((third_bound ht hn).2.2 live)
    (mul_pos (by positivity) (mul_pos (lower_pos s) (boosts_pos _)))

end D7.Zero
