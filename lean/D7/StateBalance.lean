import D7.StateDrift

/-!
# A value equation and a slope equation for a replacement

Both identities follow from the full cut table. The slope is taken
after cancelling the common zero-vertex terms. It records the effect
of a zero vertex on each adjacent positive vertex.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def regularValue (y : ℚ) (s : Side) : ℚ :=
  y * (direct s).card + (widths s).sum + y^((direct s).card+1)

def regularSlope (y : ℚ) (s : Side) : ℚ :=
  y * (direct s).sum + (markedSeries y⁻¹ (widths s) + (zeroRows s).sum.sum) +
    y^((direct s).card+1) * (Trunk.leaves s + weightSeries y⁻¹ (widths s))

def rivalValue (y : ℚ) (u w : Side) (j : Tag) : ℚ :=
  y * j.2.card + (widths w).sum + ((direct u).card + y^j.2.card) + 1

def rivalSlope (y : ℚ) (u w : Side) (j : Tag) : ℚ :=
  y * j.2.sum + (markedSeries y⁻¹ (widths w) + (zeroRows w).sum.sum) +
    (y⁻¹^degree u * ((direct u).card + y^j.2.card) + ((direct u).sum + y^j.2.card*j.1)) +
    (Trunk.leaves w + (y⁻¹^degree u + weightSeries y⁻¹ (widths w)))

variable {y : ℚ} {s t u w : Side} {j : Tag}

lemma regular_tangent (hy : 0 < y) (s : Side) :
    tangent y (fun r => positiveLine y (follow y r) (shiftRatio y r) s)
      (regularValue y s) (regularSlope y s) := by
  have e := ((labels_tangent y (direct s)).scale y).add (dark_tangent hy s)
  have f := (((follow_tangent y).power (Trunk.leaves s)).scale (y^((direct s).card+1))).mul
    (width_tangent hy (widths s))
  simpa only [positiveLine,regularValue,regularSlope,mul_one,mul_add] using e.add f

lemma rival_tangent (hy : 0 < y) (u w : Side) (j : Tag) :
    tangent y (fun r => alternativeLine y (follow y r) (shiftRatio y r) u w j)
      (rivalValue y u w j) (rivalSlope y u w j) := by
  have e := ((labels_tangent y j.2).scale y).add (dark_tangent hy w)
  have f := (shift_tangent hy (degree u)).mul
    ((labels_tangent y (direct u)).add (((follow_tangent y).power j.1).scale (y^j.2.card)))
  have k := ((follow_tangent y).power (Trunk.leaves w)).mul
    ((shift_tangent hy (degree u)).mul (width_tangent hy (widths w)))
  simpa only [alternativeLine,rivalValue,rivalSlope,mul_one,one_mul] using (e.add f).add k

theorem comparison_slopes (h : Alternative s t u w j) (hy : 1 < y) :
    regularValue y s + regularValue y t = rivalValue y u w j ∧
    regularSlope y s + regularSlope y t = rivalSlope y u w j := by
  have hy' := zero_lt_one.trans hy
  apply tangent.unique ((regular_tangent hy' s).add (regular_tangent hy' t))
    (rival_tangent hy' u w j) hy
  intro r hr
  exact first_variation y (follow y r) r⁻¹ h hy' (inv_pos.mpr hr) (follow_eq y hr)

theorem one_direct_empty (h : Alternative s t u w j) : direct s = 0 ∨ direct t = 0 := by
  have v := (comparison_slopes h (one_lt_two (α:=ℚ))).1
  have g := congrArg (Nat.cast (R:=ℚ)) h.counts
  simp only [h.degree_eq,Nat.cast_add,Nat.cast_one] at g
  simp only [regularValue,rivalValue,h.size,Nat.cast_add,Nat.cast_one,pow_succ,pow_add] at v
  have e : ((2:ℚ)^(direct s).card-1) * (2^(direct t).card-1) = 0 := by
    linear_combination (g-v)/2
  have he {c : Row} (hv : (2:ℚ)^c.card-1=0) : c=0 := by
    by_contra hc
    exact (one_lt_pow₀ (one_lt_two (α:=ℚ)) (Multiset.card_pos.mpr hc).ne').ne'
      (sub_eq_zero.mp hv)
  exact (mul_eq_zero.mp e).imp he he

end D7.State

