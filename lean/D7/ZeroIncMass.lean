import D7.ZeroIncPole

/-!
# Normalizing the leading evaluation by known type data

Each positive type of internal degree d contributes 1+2^d. A terminal
of any label therefore contributes two. An ordinary zero spoke of
weight p adds the factor 2(3/2)^p.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def typeMass (k : Kind) : ℚ := if k.2=0 then 1 else 1+2^k.1
def profileMass (m : Multiset Kind) : ℚ := (m.map typeMass).prod

def limbMass (b : Limb) : ℚ := 2^(row b).card *
  if label b = 0 then 1 else 1 + 2^(row b).card

def lowerMass (s : Trunk.Side) := (s.map limbMass).prod

def sideMass (s : Trunk.Side) : ℚ :=
  lowerMass s * (if leaves s = 0 then 1 else 1+2^degree s)

def boost (p : ℕ) : ℚ := 2*(3/2)^p

def boosts (M : Weights) : ℚ := (M.map boost).prod

lemma mass_tips (b : Limb) : profileMass ((row b).map tipType) = 2^(row b).card := by
  rw [profileMass, Multiset.map_map]
  have e : (row b).map (typeMass ∘ tipType) = (row b).map fun _ => (2:ℚ) := by
    apply Multiset.map_congr rfl
    intro i hi
    norm_num [typeMass,tipType,(row_pos b i hi).ne']
  rw [e,Multiset.map_const',Multiset.prod_replicate]

lemma profile_add (m n : Multiset Kind) : profileMass (m+n) = profileMass m * profileMass n := by
  simp [profileMass]

lemma mass_limb (b : Limb) : profileMass (State.below 2 b) = limbMass b := by
  rw [branch_level,profile_add,mass_tips]
  by_cases hb : b=0
  · subst b
    simp [limbMass,profileMass,label]
  simp [hb,profileMass,typeMass,childType,tag,limbMass,mul_comm]

lemma mass_below (s : Trunk.Side) :
    profileMass (s.map fun b : Limb => State.below 2 b).sum = lowerMass s := by
  induction s using Multiset.induction_on with
  | empty => simp [profileMass,lowerMass]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,profile_add,mass_limb,ih]
    simp [lowerMass]

lemma mass_side (s : Trunk.Side) : profileMass (State.types (n:=2) s) = sideMass s := by
  change profileMass (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,profile_add,mass_below,mul_comm]
  simp [sideMass,profileMass,centreType,typeMass,Trunk.degree]

lemma mass_match {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    sideMass s * sideMass t = sideMass u * sideMass v := by
  have e := congrArg profileMass m.types
  rw [profile_add,profile_add,mass_side s,mass_side t,mass_side u,mass_side v] at e
  exact e

lemma lower_pos (s : Trunk.Side) : 0 < lowerMass s := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  unfold limbMass
  split <;> positivity

lemma boosts_pos (M : Weights) : 0 < boosts M := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  unfold boost
  positivity

@[simp] lemma start_two : start 2 = 2 := map_ofNat _ _
@[simp] lemma start_three : start 3 = 3 := map_ofNat _ _

lemma tips_zero (b : Limb) :
    start (ordinaryTip b) = 2^(row b).card ∧
    start (markedTip b) = 2^(row b).card * 2^(row b).card ∧
    start (thirdTip b) = 0^label b * 3^(row b).card := by
  norm_num [ordinaryTip,markedTip,thirdTip,State.terminalProd,State.starProd,
    map_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma branch_lit {b : Limb} (hl : label b ≠ 0) :
    start (clearBranch b 0) = limbMass b ∧
    start (clearBranch b 1) = 2 * limbMass b ∧
    start (clearBranch b 2) = 2^(row b).card * (2+2^(row b).card) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  obtain ⟨a,c,d⟩ := tips_zero b
  norm_num [clearBranch,hb,zeroChild,hl,limbMass,a,c,d,zero_pow hl]
  constructor <;> ring

lemma branch_dark {b : Limb} (hb : b ≠ 0) (hl : label b = 0) :
    start (clearBranch b 0) = limbMass b * boost (row b).card ∧
    start (clearBranch b 1) = limbMass b * boost (row b).card := by
  have e : (2:ℚ)^(row b).card * (3/2)^(row b).card = 3^(row b).card := by
    rw [← mul_pow]
    norm_num
  obtain ⟨_,_,d⟩ := tips_zero b
  norm_num [clearBranch,hb,zeroChild,hl,limbMass,boost,poleFactor,d]
  linear_combination -2*e

lemma ordinary_entries (s : Trunk.Side) :
    start (clearSide s 0) = lowerMass s * boosts (widths s) ∧
    start (clearSide s 1) = 2^((posStars s).card) * start (clearSide s 0) := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,lowerMass,boosts,widths,zeroRows,children,posStars]
  | cons b s ih =>
    have e (i : Fin 3) : start (clearSide (b ::ₘ s) i) =
        start (clearBranch b i) * start (clearSide s i) := by simp [clearSide]
    have m : lowerMass (b ::ₘ s) = limbMass b * lowerMass s := by simp [lowerMass]
    rw [e,e,ih.2,ih.1,m,widths_cons,posStars_cons]
    by_cases hb : b=0
    · subst b
      simp [clearBranch,State.tip,limbMass,label,row]
    by_cases hl : label b=0
    · obtain ⟨a,c⟩ := branch_dark hb hl
      simp [hb,hl,a,c,boosts]
      constructor <;> ring
    obtain ⟨a,c,_⟩ := branch_lit hl
    simp [hl,a,c,pow_succ]
    constructor <;> ring

end D7.Zero
