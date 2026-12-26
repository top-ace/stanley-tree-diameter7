import D7.ZeroSquareBase

/-!
# Reading the first coefficient of the antisymmetric minor

At equal profiles the minor has no constant term, so the discarded
ordinary factor cannot change its first coefficient. Its intrinsic
unmarked part also vanishes. The coefficient is a common nonzero
multiple of the difference of the two residual sums.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K]

def firstJet : Polynomial K →+* DualNumber K := eval₂RingHom pin eps

@[simp] lemma firstJet_C (v : K) : firstJet (C v) = pin v := eval₂_C _ _
@[simp] lemma firstJet_X : firstJet (X : Polynomial K) = eps := eval₂_X _ _

lemma firstJet_coeff (f : Polynomial K) :
    (firstJet f).fst = f.coeff 0 ∧ (firstJet f).snd = f.coeff 1 := by
  induction f using Polynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp [hf.1,hg.1,hf.2,hg.2]
  | monomial n a _ =>
    rw [pow_succ,← mul_assoc,map_mul,firstJet_X]
    cases n <;> simp

variable (y z a : K)

def jetMinor (x : DualNumber K) (r : K) (s t : Trunk.Side) :=
  sideJet y z a x r s 0 * sideJet y z a x r t 2 -
    sideJet y z a x r s 2 * sideJet y z a x r t 0

lemma map_state (s : Trunk.Side) (i : Fin 3) :
    firstJet (statePoly y z a s i) =
      State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i := by
  change firstJet (State.side (n:=2) X X (C y) (C z) ((1+X)*C a) s i) = _
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i,firstJet_X,firstJet_C,firstJet_C,
    map_mul,map_add,map_one,firstJet_X,firstJet_C]
  rfl

lemma map_minor (hy : y ≠ 0) {s t : Trunk.Side} (bare : BarePair s t) :
    firstJet (minor (statePoly y z a s) (statePoly y z a t)) =
      increment (commonSum y z s + commonSum y z t) * jetMinor y z a eps (delta y) s t := by
  rw [minor,map_sub,map_mul,map_mul,map_state,map_state,map_state,map_state,
    actual_side y z a hy bare.1,actual_side y z a hy bare.1,
    actual_side y z a hy bare.2,actual_side y z a hy bare.2,increment_add,jetMinor]
  ring

lemma minor_expansion (s t : Trunk.Side) :
    Expansion (delta y) (jetMinor y z a eps (delta y) s t)
      (jetMinor y z a eps 0 s t) (jetMinor y z a 0 1 s t) :=
  ((side_expansion y z a (delta y) s 0).mul (side_expansion y z a (delta y) t 2)).sub
    ((side_expansion y z a (delta y) s 2).mul (side_expansion y z a (delta y) t 0))

variable {s t u v : Trunk.Side}

lemma twin_values (e : Twin s t) :
    plain y a s = plain y a t ∧ chosen y s = chosen y t := by
  simp [plain,chosen,e.1,e.2]

lemma minor_marked (e : Twin s t) (reg : RegularShares y a) :
    (jetMinor y z a 0 1 s t).snd = plain y a s * chosen y s *
      (residualSum y z a t - residualSum y z a s) := by
  obtain ⟨p,q⟩ := twin_values y a e
  rw [jetMinor,off_side y z a reg s,on_side y z a reg t,on_side y z a reg s,
    off_side y z a reg t,← p,← q]
  simp only [TrivSqZeroExt.snd_sub,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,
    pin_fst,pin_snd,increment_fst,increment_snd]
  ring

theorem minor_slope (e : Twin s t) (bare : BarePair s t) (hy : y ≠ 0)
    (reg : RegularShares y a) :
    (minor (statePoly y z a s) (statePoly y z a t)).coeff 1 =
      delta y * (plain y a s * chosen y s) * (residualSum y z a t - residualSum y z a s) := by
  have eq : jetMinor y z a eps 0 s t = 0 := by
    rw [jetMinor, unmarked_side y z a e.1 e.2]
    ring
  have h := minor_expansion y z a s t
  have b := h.main
  have c := h.slope
  rw [eq,TrivSqZeroExt.fst_zero] at b
  rw [eq,TrivSqZeroExt.snd_zero,zero_add,minor_marked y z a e reg] at c
  rw [← (firstJet_coeff _).2,map_minor y z a hy bare,DualNumber.snd_mul,b,c,increment_fst]
  ring

lemma minor_scale_ne (hy : y ≠ 0) (hy' : y ≠ 1) (reg : RegularShares y a) (s : Trunk.Side) :
    delta y * (plain y a s * chosen y s) ≠ 0 := by
  apply mul_ne_zero (delta_ne y hy')
  apply mul_ne_zero
  · apply Multiset.prod_ne_zero
    intro h
    obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
    exact (reg p (widths_positive s p hp)).1 e
  apply mul_ne_zero (pow_ne_zero _ hy)
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  exact (reg p (widths_positive s p hp)).2 e

end D7.Zero
