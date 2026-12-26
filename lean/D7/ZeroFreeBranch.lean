import D7.ZeroFreeTip

/-!
# Hiding all zero children and transmitting all positive children

The two normalizations differ by −s per zero child. Each positive
branch sends its mean at the special state and its centred polynomial
at the ordinary states. A direct terminal has empty row and hence
centred polynomial zero.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [CommRing K] (s : K) (μ : ℕ → K)

def rowMean (c : Row) := Hub.functional μ (rowForm s c)
def rowDefect (c : Row) := C (rowMean s μ c) - rowForm s c

def volume (b : Limb) := label b + (row b).sum

def freeBranch (b : Limb) := Hub.branch (freeFunctional s μ) (Hub.limb (freeFunctional s μ) (tag b))

lemma limb_series (hm : unitMoments μ) (b : Limb) :
    SeriesLead (substitute s (Hub.limb (freeFunctional s μ) (tag b)))
      (row b).card (C (s^volume b) * rowForm s (row b)) := by
  have hx : dropEx K (substitute s (X^label b)) = C (s^label b) := by
    rw [map_pow,substitute_X,map_pow,drop_centre,map_pow]
  have h := (row_ordinary s μ hm (row b) (row_pos b)).left (substitute s (X^label b))
  rw [hx,← mul_assoc,← map_mul (C : K →+* Polynomial K),←pow_add] at h
  rw [Hub.limb,map_mul]
  exact h

lemma limb_closed (hm : unitMoments μ) (b : Limb) :
    ScalarLead (lifted μ (substitute s (Hub.limb (freeFunctional s μ) (tag b))))
      (row b).card (s^volume b * rowMean s μ (row b)) := by
  have h := lift_close μ (limb_series s μ hm b)
  rw [Hub.scalar] at h
  exact h

lemma positive_special_zero {b : Limb} (h : label b ≠ 0) :
    special K (Hub.limb (freeFunctional s μ) (tag b)) = 0 := by
  rw [Hub.limb,tag,map_mul,map_pow,special_X]
  simp [zero_pow h]

lemma positive_special (hm : unitMoments μ) {b : Limb} (h : label b ≠ 0) :
    ScalarLead (special K (freeBranch s μ b)) (row b).card
      (s^volume b * rowMean s μ (row b)) := by
  rw [freeBranch,free_special_branch s μ hm,positive_special_zero s μ h,sub_zero]
  exact limb_closed s μ hm b

lemma positive_ordinary (hm : unitMoments μ) {b : Limb} (h : label b ≠ 0) :
    SeriesLead (substitute s (freeBranch s μ b)) (row b).card
      (C (s^volume b) * rowDefect s μ (row b)) := by
  rw [freeBranch,free_ordinary_branch s μ hm,positive_special_zero s μ h,mul_zero,map_zero,zero_add]
  have a := lift_scalar (limb_closed s μ hm b)
  have k := (limb_series s μ hm b).left (C X*displacementX s-1)
  have e : C (s^volume b * rowMean s μ (row b)) + dropEx K (C X * displacementX s - 1) *
      (C (s^volume b) * rowForm s (row b)) = C (s^volume b) * rowDefect s μ (row b) := by
    simp [rowDefect,sub_eq_add_neg,mul_add]
  rw [← e]
  exact a.add k

lemma dark_special_input (hm : unitMoments μ) {b : Limb} (hl : label b = 0) :
    dropE K (special K (Hub.limb (freeFunctional s μ) (tag b))) = s^volume b := by
  rw [Hub.limb,tag]
  simp only [hl,pow_zero,one_mul,volume,zero_add]
  exact row_special s μ hm (row b) (row_pos b)

lemma dark_size {b : Limb} (hb : b ≠ 0) (hl : label b = 0) : 0 < (row b).card := by
  rw [← zero_add (row b).card,← hl,total_size,hl]
  exact Multiset.card_pos.mpr hb

lemma dark_special (hm : unitMoments μ) {b : Limb} (hb : b ≠ 0) (hl : label b = 0) :
    ScalarLead (special K (freeBranch s μ b)) 0 (-(s^volume b)) := by
  have e := (limb_closed s μ hm b).forget (dark_size hb hl) dropE_X
  rw [freeBranch,free_special_branch s μ hm]
  refine ⟨_,by rw [pow_zero,one_mul],?_⟩
  rw [map_sub,e,dark_special_input s μ hm hl,zero_sub]

lemma dark_ordinary (hm : unitMoments μ) {b : Limb} (hb : b ≠ 0) (hl : label b = 0) :
    SeriesLead (substitute s (freeBranch s μ b)) 0 (C (s^volume b * s)) := by
  have e := (limb_closed s μ hm b).forget (dark_size hb hl) dropE_X
  have f := (limb_series s μ hm b).forget (dark_size hb hl) (by simp)
  rw [freeBranch,free_ordinary_branch s μ hm]
  refine ⟨_,by rw [pow_zero,one_mul],?_⟩
  rw [map_add,map_add,map_mul (dropEx K),f,mul_zero,add_zero,dropEx_C,dropEx_C,e,
    map_zero,add_zero,map_mul,dropE_C,dark_special_input s μ hm hl,mul_comm s]

end D7.Zero
