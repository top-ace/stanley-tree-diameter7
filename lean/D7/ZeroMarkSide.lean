import D7.ZeroMarkBranch

/-!
# Removing the common ordinary factor from a pair of zero centres

The full profile supplies the slope of the common factor. The other
entries retain the zero rows individually and sum the ordinary
neighbour contributions at their own centre.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K] (y z a : K)

def commonSum (s : Trunk.Side) : K := (s.map (baseSum y z)).sum
def centreSum (s : Trunk.Side) : K := (s.map (posMark y z)).sum

def typeSum (m : Multiset Kind) :=
  (m.map fun p => if p.2=0 then 0 else y^p.1*z^p.2).sum

lemma type_sum_add (m n : Multiset Kind) : typeSum y z (m+n) = typeSum y z m + typeSum y z n := by
  simp [typeSum]

lemma limb_sum (b : Limb) : typeSum y z (State.below 2 b) = baseSum y z b := by
  have e : typeSum y z ((row b).map tipType) = labelSum z (row b) := by
    rw [typeSum,Multiset.map_map,labelSum]
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i hi
    simp [tipType,(row_pos b i hi).ne']
  rw [branch_level,type_sum_add,e]
  by_cases hb : b = 0
  · subst b
    simp [typeSum,baseSum,posMark,label]
  simp [hb,typeSum,childType,tag,baseSum,posMark,neighbour,add_comm]

lemma common_profile {s : Trunk.Side} (hs : leaves s = 0) :
    typeSum y z (State.types (n:=2) s) = commonSum y z s := by
  have e (v : Trunk.Side) :
      typeSum y z (v.map fun b : Limb => State.below 2 b).sum = commonSum y z v := by
    induction v using Multiset.induction_on with
    | empty => simp [typeSum,commonSum]
    | cons b v ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,type_sum_add,limb_sum,ih]
      simp [commonSum]
  change typeSum y z (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,type_sum_add,e]
  simp [typeSum,centreType,hs]

def sideJet (x : DualNumber K) (r : K) (s : Trunk.Side) (i : Fin 3) :=
  ![1, pin y ^ (posStars s).card,
    pin y ^ (posStars s).card * increment (r * centreSum y z s)] i *
  ((zeroRows s).map fun c => childJet y a x c.card (increment (r * labelSum z c)) i).prod

def normalJet (x : DualNumber K) (r : K) (s t : Trunk.Side) :=
  State.joined x x (pin y) ((1+x)*pin a) (sideJet y z a x r s) (sideJet y z a x r t)

lemma jet_dark_cons (x : DualNumber K) (r : K) {b : Limb} (hb : b ≠ 0) (hl : label b = 0)
    (s : Trunk.Side) (i : Fin 3) :
    sideJet y z a x r (b ::ₘ s) i =
      childJet y a x (row b).card (increment (r * labelSum z (row b))) i * sideJet y z a x r s i := by
  have hr : row b ≠ 0 := by
    intro e
    apply hb
    rw [simple_eq e,hl,Multiset.replicate_zero]
  simp [sideJet,posStars_cons,hl,centreSum,posMark,zeroRows,children,hr]
  ring

lemma jet_lit_cons (x : DualNumber K) (r : K) {b : Limb} (hl : label b ≠ 0)
    (s : Trunk.Side) (i : Fin 3) :
    sideJet y z a x r (b ::ₘ s) i =
      litJet y (increment (r*posMark y z b)) i * sideJet y z a x r s i := by
  have e : zeroRows (b ::ₘ s) = zeroRows s := by
    by_cases h : row b = 0 <;> simp [zeroRows,children,h,hl]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [sideJet,e,posStars_cons,hl,centreSum,mul_add,increment_add,litJet,pow_succ] <;> ring

lemma actual_side (hy : y ≠ 0) {s : Trunk.Side} (hs : leaves s = 0) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i =
      increment (commonSum y z s) * sideJet y z a eps (delta y) s i := by
  induction s using Multiset.induction_on with
  | empty =>
    rcases State.states i with rfl|rfl|rfl <;>
      simp [State.upperThree,commonSum,sideJet,posStars,zeroRows,children,centreSum]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    have e : commonSum y z (b ::ₘ s) = baseSum y z b + commonSum y z s := by simp [commonSum]
    rw [State.upper_cons,ih hs',e,increment_add]
    by_cases hl : label b = 0
    · rw [jet_dark_cons y z a _ _ hb hl,← actualLimb,dark_limb_jet y z a hy hb hl]
      ring
    rw [jet_lit_cons y z a _ _ hl,← actualLimb,lit_limb_jet y z a hy hl]
    ring

lemma normal_core (hy : y ≠ 0) {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0) :
    jetCore y z a s t =
      increment (commonSum y z s + commonSum y z t) * normalJet y z a eps (delta y) s t := by
  have e (u : Trunk.Side) (hu : leaves u = 0) :
      State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) u =
      fun i => increment (commonSum y z u) * sideJet y z a eps (delta y) u i :=
    funext (actual_side y z a hy hu)
  change State.joined eps eps (pin y) ((1+eps)*pin a)
    (State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) s)
    (State.side (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) t) = _
  rw [e s hs, e t ht, normalJet, State.joined, State.joined,
    increment_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [State.transfer_scale]
  ring

theorem normal_jet_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hs : BarePair s t) (hu : BarePair u v) (hy : y ≠ 0) (h : y+a = z*(1+a)) :
    normalJet y z a eps (delta y) s t = normalJet y z a eps (delta y) u v := by
  have e := congrArg (typeSum y z) m.types
  rw [type_sum_add,type_sum_add,common_profile y z hs.1,common_profile y z hs.2,
    common_profile y z hu.1,common_profile y z hu.2] at e
  have he := jet_core_eq m h
  rw [normal_core y z a hy hs.1 hs.2,normal_core y z a hy hu.1 hu.2,e] at he
  exact (increment_unit _).mul_left_cancel he

end D7.Zero
