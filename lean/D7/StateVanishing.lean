import D7.StateDarkSlope

/-!
# The vanished leading centre factor

If the first centre has no direct terminals and no positive children,
the coefficient at the nominal order is zero. At the following order
only one linear correction survives. The cleared version also covers
yb = a, where the rational expression has a pole.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ) {s t : Side}

lemma bare_parts (h : effective s = 0) : direct s = 0 ∧ positive s = 0 := by
  unfold effective at h
  exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩

lemma bare_reduced (h : effective s = 0) (k w : ℚ) :
    reducedTerm a b y k w s = darkProduct a b y k w s := by
  obtain ⟨e,d⟩ := bare_parts h
  simp [reducedTerm,e,d,shrunk]

lemma bare_pulse (h : effective s = 0) (w : ℚ) :
    centrePulse a b y w s = darkProduct a b y 1 a s +
      pulse w * ((1+X)^Trunk.leaves s * darkProduct a b y y b s) := by
  rw [centrePulse,unselected,selected,bare_reduced a b y h,bare_reduced a b y h,
    h,pow_zero,one_mul]

lemma bare_zero (h : effective s = 0) (w : ℚ) : eval 0 (centrePulse a b y w s) = 0 := by
  rw [centrePulse_zero,centreFactor,h,(bare_parts h).1]
  simp [residue]

def numerator (w : ℚ) (s : Side) := (y*b-a)*(w-Trunk.leaves s) + correction a b y s

lemma centre_slope (h : effective s = 0) (w : ℚ) :
    (y*b-a) * (centrePulse a b y w s).coeff 1 =
      numerator a b y w s * darkScale a b y s := by
  rw [bare_pulse a b y h,coeff_add,linear_product,linear_product,
    coeff_one_add_X_pow,Nat.choose_one_right,eval_mul,eval_pow,eval_add,
    eval_one,eval_X,add_zero,one_pow,one_mul,darkProduct_zero,pulse,eval_sub,eval_mul,
    eval_C,eval_X,eval_one,coeff_sub,coeff_C_mul,coeff_X,coeff_one,numerator]
  simp only [ite_true,ite_eq_right one_ne_zero]
  linear_combination dark_product_slope a b y s

def nextFactor (s t : Side) :=
  numerator a b y a s * residue a (direct t) -
    numerator a b y b s * y^effective t * residue b (direct t)

lemma tree_slope (h : effective s = 0) (t : Side) :
    (y*b-a) * (treePulse a b y s t).coeff 1 =
      darkScale a b y s * sideScale a b y t * nextFactor a b y s t := by
  rw [treePulse,coeff_add,linear_product,linear_product,linear_product,eval_mul,
    bare_zero a b y h,bare_zero a b y h,selected_zero,unselected_zero,
    pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one,nextFactor,sideScale]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  linear_combination
    (residue a (direct t) * (litScale a b y t * darkScale a b y t)) * centre_slope a b y h a -
    (y^effective t * residue b (direct t) * (litScale a b y t * darkScale a b y t)) *
      centre_slope a b y h b

theorem vanishing_centre (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) :
    (deformation a b y s t).coeff (litCount s + litCount t) = 0 := by
  rw [positive_leading a b y hs ht,centreFactor,h,(bare_parts h).1]
  simp [residue]

theorem next_coefficient (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) :
    (y*b-a) * (deformation a b y s t).coeff (litCount s + litCount t + 1) =
      y * (darkScale a b y s * sideScale a b y t * nextFactor a b y s t) := by
  rw [deformation_factor a b y hs ht,add_comm _ 1,coeff_X_pow_mul,coeff_C_mul,
    mul_left_comm,tree_slope a b y h]

def corrected (w : ℚ) (s : Side) :=
  w - Trunk.leaves s + (singleRows s).card - (y-1)*(singleLabels s:ℚ)/(y*b-a)

lemma clear_correction (hg : y*b-a ≠ 0) (w : ℚ) :
    numerator a b y w s = (y*b-a) * corrected a b y w s := by
  unfold numerator correction corrected
  field_simp
  ring

theorem cancellation_formula (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) (hg : y*b-a ≠ 0) :
    (deformation a b y s t).coeff (litCount s + litCount t + 1) =
      y * darkScale a b y s * sideScale a b y t *
      (corrected a b y a s * residue a (direct t) -
        corrected a b y b s * y^effective t * residue b (direct t)) := by
  apply mul_left_cancel₀ hg
  rw [next_coefficient a b y hs ht h,nextFactor,clear_correction a b y hg,
    clear_correction a b y hg]
  ring

end D7.State

