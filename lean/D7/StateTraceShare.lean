import D7.StateTraceScore

/-!
# A terminal row and its selected share

The first parameter a is negative. At b = a + ε the normalized
terminal product changes by the sum of 1/(a−ℓ). Thus the selected
share has a derivative equal to that sum times Q(1−Q).
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def south (a : ℚ) : Jet := ⟨a,0⟩
def north (a : ℚ) : Jet := ⟨a,1⟩
def sigmaRow (a : ℚ) (c : Row) := (c.map fun i : ℕ => (a-i)⁻¹).sum
def Frow (a : ℚ) (c : Row) := flow (residue a c) 0
def Grow (a : ℚ) (c : Row) := flow (residue a c) (sigmaRow a c)

def share (n : ℕ) : ℚ := -(2:ℚ)^n/(1-2^n)
def weightSlope (n : ℕ) := share n * (1-share n)
def signedShare (a : ℚ) (p : Tag) : Jet :=
  ⟨share p.1,weightSlope p.1 * sigmaRow a p.2⟩

def normalized (a : ℚ) (p : Tag) := Frow a p.2 + (-1)*2^p.1*Grow a p.2

variable {a : ℚ}

lemma pole_avoid (h : a < 0) (i : ℕ) : a-(i:ℚ) ≠ 0 := by
  have : (0:ℚ) ≤ i := by positivity
  linarith

lemma residue_ne (h : a < 0) (c : Row) : residue a c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  exact pole_avoid h i hi

lemma unit_jet {x : Jet} (h : x.fst ≠ 0) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma needle_zero (w : Jet) (i : ℕ) : eval 0 (needleTerm w i) = w-i := by
  induction i with
  | zero => simp [needleTerm]
  | succ i ih =>
    simp [needleTerm,ih]
    ring

lemma south_zero (a : ℚ) (c : Row) : eval 0 (needleRow (south a) c) = Frow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [needleRow,Frow,residue,flow_one]
  | cons i c ih =>
    rw [needleRow,Multiset.map_cons,Multiset.prod_cons,eval_mul,←needleRow,ih,needle_zero]
    have e : south a - i = flow (a-i) 0 := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_natCast,flow_fst]; rfl
      rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_natCast,flow_snd,mul_zero,sub_zero]; rfl
    rw [e,Frow,Frow,flow_mul,zero_add]
    simp [residue]

lemma north_zero (h : a < 0) (c : Row) : eval 0 (needleRow (north a) c) = Grow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [needleRow,Grow,residue,sigmaRow,flow_one]
  | cons i c ih =>
    rw [needleRow,Multiset.map_cons,Multiset.prod_cons,eval_mul,←needleRow,ih,needle_zero]
    have e : north a - i = flow (a-i) (a-i)⁻¹ := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_natCast,flow_fst]; rfl
      rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_natCast,flow_snd,
        mul_inv_cancel₀ (pole_avoid h i),sub_zero]; rfl
    rw [e,Grow,Grow,flow_mul]
    simp [residue,sigmaRow]

lemma south_scored (h : a < 0) (c : Row) :
    Scored (needleRow (south a) c) (Frow a c) (score (needleRow (south a) c)) :=
  scored (south_zero _ _) (unit_jet (residue_ne h _))

lemma north_scored (h : a < 0) (c : Row) :
    Scored (needleRow (north a) c) (Grow a c) (score (needleRow (north a) c)) :=
  scored (north_zero h _) (unit_jet (residue_ne h _))

lemma two_jet (n : ℕ) : (2:Jet)^n = flow (2^n) 0 := by
  have h : (2:Jet) = fixed 2 := by
    apply TrivSqZeroExt.ext
    · rfl
    rw [fixed_snd]; rfl
  rw [h,fixed_pow]
  rfl

lemma signed_fst (a : ℚ) (p : Tag) : (signedShare a p).fst = share p.1 := rfl
lemma signed_snd (a : ℚ) (p : Tag) :
    (signedShare a p).snd = weightSlope p.1 * sigmaRow a p.2 := rfl

lemma normalized_fst (a : ℚ) (p : Tag) :
    (normalized a p).fst = (1-2^p.1)*residue a p.2 := by
  rw [normalized,two_jet]
  simp [Grow,Frow,flow_fst]
  ring

lemma normalized_snd (a : ℚ) (p : Tag) :
    (normalized a p).snd = -2^p.1*residue a p.2*sigmaRow a p.2 := by
  rw [normalized,two_jet]
  simp [Grow,Frow,flow_fst,flow_snd]
  ring

lemma share_ne {n : ℕ} (hn : 0<n) : (1:ℚ)-2^n ≠ 0 :=
  sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℚ)<2) hn.ne').ne

lemma normalized_unit (h : a < 0) {p : Tag} (hp : 0 < p.1) : IsUnit (normalized a p) := by
  apply unit_jet
  rw [normalized_fst]
  exact mul_ne_zero (share_ne hp) (residue_ne h _)

lemma share_eq {p : Tag} (hp : 0 < p.1) (a : ℚ) :
    normalized a p * signedShare a p = (-1)*2^p.1*Grow a p.2 := by
  have hn := share_ne hp
  have he := two_jet p.1
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,normalized_fst,signed_fst,he]
    simp [Grow,flow_fst,share]
    field_simp
  rw [DualNumber.snd_mul,normalized_fst,normalized_snd,signed_fst,signed_snd,he]
  simp [Grow,flow_fst,flow_snd,weightSlope,share]
  field_simp
  ring

lemma weightSlope_ne {n : ℕ} (hn : 0<n) : weightSlope n ≠ 0 := by
  have h := share_ne hn
  unfold weightSlope share
  apply mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) h)
  intro e
  field_simp at e
  linarith

end D7.State
