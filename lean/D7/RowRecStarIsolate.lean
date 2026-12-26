import D7.RowRecStarResidue

/-! # The grouped labels at the isolated zero vertices -/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows)
open D7.Zero (formalZ LabelField labelSum varY constY plain chosen phi offFactor rowWeight bucket)

variable {s t u v : Trunk.Side} {p : ℕ}

lemma spoke_cancellation (s : Trunk.Side) (p : ℕ) :
    plain formalZ (-(formalZ^p)⁻¹) s * -labelSum (slotRoot formalZ p) (bucket s p) = 0 := by
  by_cases h : p ∈ widths s
  · have q : plain formalZ (-(formalZ^p)⁻¹) s = 0 :=
      Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr ⟨p,h,off_zero p⟩)
    exact mul_eq_zero_of_left q _
  simp [D7.Zero.bucket_empty h,labelSum]

lemma star_no_residue (hp : 0<p) (s t : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rawStar (constY formalZ) (varY LabelField) (starTilt formalZ) s t) 0 := by
  have y := at_literal (slotRoot formalZ p) formalZ
  have a := off_root hp
  have h := ((y.plain_at a s).mul (slotDen_rows hp s)).add
    ((slotDen_zero hp).mul ((a.mul (y.chosen_at s)).mul (y.load_at (at_var _) formal_powers s t)))
  rw [spoke_cancellation,zero_mul,add_zero] at h
  rw [rawStar,mul_add,mul_left_comm (slotDen p)]
  exact h

lemma star_residue (hp : 0<p) (s t : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rawPole (constY formalZ) (varY LabelField) (starTilt formalZ) s t)
      (starWeight formalZ (-(formalZ^p)⁻¹) s * -labelSum (slotRoot formalZ p) (bucket t p)) := by
  have y := at_literal (slotRoot formalZ p) formalZ
  have a := off_root hp
  have h := (star_no_residue hp s t).add
    (((y.plain_at a s).add (a.mul (y.chosen_at s))).mul (slotDen_rows hp t))
  rw [zero_add] at h
  rw [rawPole,mul_add,mul_left_comm (slotDen p) (starWeight _ _ _)]
  exact h

theorem StarData.isolate_groups (e : StarData s t u v) (p : ℕ) : bucket t p=bucket v p := by
  by_cases h : p ∈ widths t
  · have hp := Trunk.widths_positive t p h
    have nz : formalZ≠0 := D7.Zero.varY_ne _
    have un : constY formalZ≠1 := by
      intro k
      have w := at_literal 0 formalZ
      rw [k] at w
      exact D7.Zero.formalZ_ne (w.unique (at_one _))
    have r := e.raw_eq (constY formalZ) (varY LabelField) (starTilt formalZ)
      (constY_ne nz) un (tilt_rule _) (tilt_regular D7.Zero.formalZ_ne formal_powers)
    have m := star_residue hp s t
    rw [r] at m
    have k := m.unique (star_residue hp u v)
    have b (y a : LabelField) : starWeight y a s=starWeight y a u := by
      rw [starWeight,starWeight,plain,plain,chosen,chosen,e.radius,e.spokes]
    rw [←b] at k
    exact slotRoot_inj hp (neg_injective (mul_left_cancel₀ (e.star_root p) k))
  rw [D7.Zero.bucket_empty h,D7.Zero.bucket_empty (show p ∉ widths v from e.isolates ▸ h)]

lemma StarData.isolate_sum (e : StarData s t u v) {K : Type} [Field K] (z : K) (f : ℕ → K) :
    rowWeight z f t=rowWeight z f v := by
  let S := (widths t).toFinset
  have ht : ∀ p ∈ widths t, p ∈ S := fun _ hp => Multiset.mem_toFinset.mpr hp
  have hv : ∀ p ∈ widths v, p ∈ S := by rw [←e.isolates];exact ht
  rw [D7.Zero.bucket_sum z t S f ht,D7.Zero.bucket_sum z v S f hv]
  simp only [e.isolate_groups]

theorem StarData.raw_star (e : StarData s t u v) {K : Type} [Field K] (y z a : K)
    (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    rawStar y z a s t=rawStar y z a u v := by
  have h := e.raw_eq y z a hy hy' rule reg
  have b : starWeight y a s=starWeight y a u := by
    rw [starWeight,starWeight,plain,plain,chosen,chosen,e.radius,e.spokes]
  rw [rawPole,rawPole,e.isolate_sum,b] at h
  exact add_right_cancel h

end D7.RowRec
