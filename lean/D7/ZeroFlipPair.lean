import D7.ZeroFlipThird

/-!
# Complete reversed specialization of the joined three-state sum

The two selected ordinary entries have the full degree. The other
ordinary entry loses the effective degree. With at least two positive
children in total, the terms involving two losses vanish at r = 0.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z a r : K)

def revZero (s : Trunk.Side) :=
  flippedBase x z r s * ((zeroRows s).map (flippedDark x z a r r)).prod

def revOne (s : Trunk.Side) :=
  flippedBase x z r s * ((zeroRows s).map (flippedDark x z a r 1)).prod

def barPair (s t : Trunk.Side) :=
  flipped x z a r s * flipped x z a r t +
    a * (r^(effective s+(positive t).card-1) * (revZero x z a r s * reversedThird x z r t) +
      r^((positive s).card+effective t-1) * (reversedThird x z r s * revZero x z a r t) +
      x * (r^(positive t).card * (revOne x z a r s * reversedThird x z r t) +
        r^(positive s).card * (reversedThird x z r s * revOne x z a r t)) -
      (1+r*x)*r^((positive s).card+(positive t).card-1) *
        (reversedThird x z r s * reversedThird x z r t))

def countBright (s t : Trunk.Side) := (positive s).card + (positive t).card

lemma exponent_gaps {s t : Trunk.Side} (h : 2 ≤ countBright s t) :
    1 < effective s+(positive t).card ∧ 1 < (positive s).card+effective t ∧
    1 < (positive s).card+(positive t).card := by
  unfold countBright at h
  unfold effective
  omega

lemma positive_gaps {s t : Trunk.Side} (h : 0 < countBright s t) :
    0 < effective s+(positive t).card ∧ 0 < (positive s).card+effective t ∧
    0 < (positive s).card+(positive t).card := by
  unfold countBright at h
  unfold effective
  omega

lemma bar_expand {s t : Trunk.Side} (h : 0 < countBright s t) :
    r * barPair x z a r s t =
    r * flipped x z a r s * flipped x z a r t +
      a * ((r^effective s * revZero x z a r s) * (r^(positive t).card * reversedThird x z r t) +
        (r^(positive s).card * reversedThird x z r s) * (r^effective t * revZero x z a r t) +
        r*x * (revOne x z a r s * (r^(positive t).card * reversedThird x z r t) +
          (r^(positive s).card * reversedThird x z r s) * revOne x z a r t) -
        (1+r*x)*((r^(positive s).card * reversedThird x z r s) *
          (r^(positive t).card * reversedThird x z r t))) := by
  obtain ⟨l,k,n⟩ := positive_gaps h
  have e {i j : ℕ} (p : 0 < i+j) : r * r^(i+j-1) = r^i*r^j := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega),pow_add]
  rw [barPair]
  linear_combination a * (revZero x z a r s * reversedThird x z r t) * e l +
    a * (reversedThird x z r s * revZero x z a r t) * e k -
    a * (1+r*x) * (reversedThird x z r s * reversedThird x z r t) * e n

variable (y g : K) (hr : r*y=1)

include hr in
lemma reversed_entries {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    r^effective s * revZero x z (r*g) r s = r^exponent s * leftState x x y z g s ∧
    revOne x z (r*g) r s = r^exponent s * rightState x x y z g s ∧
    r^(positive s).card * reversedThird x z r s = r^exponent s * upperThree x x y z g s 2 := by
  have e := term_reverse x z r y g hr s 1
  have f := term_reverse x z r y g hr s y
  rw [mul_one] at e
  rw [hr] at f
  have k : r^effective s * y^effective s=1 := by rw [←mul_pow,hr,one_pow]
  refine ⟨?_,?_,?_⟩
  · rw [revZero,←e,exponent,pow_add,leftState]
    ring
  · rw [revOne,←f,exponent,pow_add,rightState,hs,pow_zero,mul_one]
    linear_combination -r^(lightCount s + dimCount s) * ordinaryTerm x x y z g y x s * k
  rw [←third_reverse x z r y g hr hs,←cost_exponent s,pow_add]
  ring

lemma core_join_three (s t : Trunk.Side) :
    scaledCore (n:=2) x x y z g s t =
    y * ((leftState x x y z g s + x*rightState x x y z g s) *
      (leftState x x y z g t + x*rightState x x y z g t)) +
    g * (y * (leftState x x y z g s * upperThree x x y z g t 2 +
      upperThree x x y z g s 2 * leftState x x y z g t) +
      x * (rightState x x y z g s * upperThree x x y z g t 2 +
        upperThree x x y z g s 2 * rightState x x y z g t) -
      (y+x) * (upperThree x x y z g s 2 * upperThree x x y z g t 2)) := by
  change joined x x y g (upperThree x x y z g s) (upperThree x x y z g t) = _
  simp [joined,vertex,transfer,Fin.sum_univ_three,(upper_states x x y z g s).1,
    (upper_states x x y z g s).2,(upper_states x x y z g t).1,(upper_states x x y z g t).2]
  ring

include hr in
theorem bar_reverse {s t : Trunk.Side} (hs : BarePair s t) (h : 0 < countBright s t) :
    r*barPair x z (r*g) r s t = r^(exponent s+exponent t+2) *
      scaledCore (n:=2) x x y z g s t := by
  obtain ⟨l₀,l₁,l₂⟩ := reversed_entries x z r y g hr hs.1
  obtain ⟨k₀,k₁,k₂⟩ := reversed_entries x z r y g hr hs.2
  rw [bar_expand _ _ _ _ h,l₀,l₁,l₂,k₀,k₁,k₂,
    ←side_reverse x z r y g hr,←side_reverse x z r y g hr,core_join_three,pow_add,pow_add]
  let A := leftState x x y z g s
  let B := rightState x x y z g s
  let D := upperThree x x y z g s 2
  let U := leftState x x y z g t
  let V := rightState x x y z g t
  let W := upperThree x x y z g t 2
  linear_combination -(r^exponent s * r^exponent t * r *
    ((A+x*B)*(U+x*V)+g*(A*W+D*U-D*W))) * hr

end D7.Zero
