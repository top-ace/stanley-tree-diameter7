import D7.ZeroSquareMixture

/-!
# Three polynomial entries of a bare centre

Each zero row contributes the mixture for its state. The other
branches give a common terminal product and ordinary type factors.
Both are kept over the polynomial ring throughout this calculation.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z a : K)

def mixLeft (i : Fin 3) (p : ℕ) : Polynomial K :=
  ![1+X*C (y^p), C y*(1+X*C (y^p)), C y+X*C (y^p)] i

def mixRight (i : Fin 3) (_ : ℕ) : Polynomial K :=
  ![(1+X)*C a,(1+X)*C a,-(C y+X)] i

def brightFactor (i : Fin 3) (k : Kind) : Polynomial K :=
  ![1+X*C (y^k.1*z^k.2), C y*(1+X*C (y^k.1*z^k.2)), C y+X*C (y^k.1*z^k.2)] i

def brightLabels (s : Trunk.Side) := ((s.filter fun b => label b ≠ 0).map row).sum

def brightPart (s : Trunk.Side) (i : Fin 3) :=
  terminalSeries 1 z (brightLabels s) * ((neighbours s).map (brightFactor y z i)).prod

def darkPart (A : Multiset Row) (i : Fin 3) :=
  (A.map (mixture y z (mixLeft y i) (mixRight y a i))).prod

def statePoly (s : Trunk.Side) :=
  State.upperThree X X (C y) (C z) ((1+X)*C a) s

lemma terminal_series_add (u v : Row) :
    terminalSeries y z (u+v) = terminalSeries y z u * terminalSeries y z v := by
  simp [terminalSeries]

lemma regular_series (m : Row) :
    State.terminalProd X (C z) m = terminalSeries 1 z m := by
  simp [State.terminalProd,terminalSeries]

lemma dark_series (m : Row) :
    State.starProd X (C y) (C z) m = terminalSeries y z m := by
  simp [State.starProd,terminalSeries]

lemma dark_mixture {b : Limb} (hb : b ≠ 0) (hl : label b = 0) (i : Fin 3) :
    State.message X X (C y) (C z) ((1+X)*C a) 2 b i =
      mixture y z (mixLeft y i) (mixRight y a i) (row b) := by
  obtain ⟨h,k,l⟩ := State.three_below X X (C y) (C z) ((1+X)*C a) b
  rw [State.three_limb _ _ _ _ _ hb]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [State.transfer,h,k,l,hl,mixture,mixLeft,mixRight,regular_series,dark_series] <;> ring

lemma bright_mixture {b : Limb} (hl : label b ≠ 0) (i : Fin 3) :
    State.message X X (C y) (C z) ((1+X)*C a) 2 b i =
      terminalSeries 1 z (row b) * brightFactor y z i (childType (tag b)) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  obtain ⟨h,k,l⟩ := State.three_below X X (C y) (C z) ((1+X)*C a) b
  rw [State.three_limb _ _ _ _ _ hb]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [State.transfer,h,k,l,zero_pow hl,regular_series,brightFactor,tag,childType] <;> ring

lemma state_formula {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    statePoly y z a s i = brightPart y z s i * darkPart y z a (zeroRows s) i := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [statePoly,State.upperThree,brightPart,brightLabels,terminalSeries,neighbours,
      darkPart,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [statePoly,State.upper_cons,← statePoly,ih hs']
    by_cases hl : label b=0
    · have hr : row b ≠ 0 := by
        intro e
        apply hb
        rw [simple_eq e,hl,Multiset.replicate_zero]
      rw [dark_mixture y z a hb hl]
      simp [brightPart,brightLabels,neighbours,darkPart,zeroRows,children,hl,hr]
      ring
    have e : zeroRows (b ::ₘ s) = zeroRows s := by
      by_cases h : row b = 0 <;> simp [zeroRows,children,h,hl]
    rw [e,bright_mixture y z a hl]
    simp [brightPart,brightLabels,neighbours,hl,terminal_series_add]
    ring

lemma mix_at_zero (i : Fin 3) (p : ℕ) :
    mixBase y (mixLeft y i) (mixRight y a i) p =
      ![1+a*y^p, y+a*y^p,y*(1-y^p)] i := by
  rcases State.states i with rfl|rfl|rfl <;>
    simp [mixBase,mixLeft,mixRight,coeff_zero_eq_eval_zero,eval_mul]
  ring

def AllRegular :=
  y ≠ 0 ∧ a ≠ 0 ∧ RegularShares y a ∧ ∀ p : ℕ, 0 < p → y+a*y^p ≠ 0

lemma mix_base_ne (h : AllRegular y a) (i : Fin 3) (p : ℕ) (hp : 0 < p) :
    mixBase y (mixLeft y i) (mixRight y a i) p ≠ 0 := by
  rw [mix_at_zero]
  obtain ⟨hy,_,reg,mid⟩ := h
  rcases State.states i with rfl|rfl|rfl
  · exact (reg p hp).1
  · exact mid p hp
  exact mul_ne_zero hy (reg p hp).2

lemma full_regular {F : Type} [Field F] {b : F} (hb : b ≠ 1) :
    AllRegular (varY F) (tilt b) := by
  refine ⟨varY_ne _,embedY_ne (tilt_ne hb),formal_shares b,?_⟩
  intro p hp
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [pow_succ,← mul_assoc,← one_add_mul]
  apply mul_ne_zero _ (varY_ne _)
  change offFactor (varY F) (tilt b) p ≠ 0
  by_cases he : p=0
  · subst p
    rw [off_embed]
    apply embedY_ne
    intro h
    have e := congrArg (eval 0) h
    apply tilt_constant hb
    simpa [offPoly] using e
  exact (formal_shares b p (Nat.pos_of_ne_zero he)).1

end D7.Zero
