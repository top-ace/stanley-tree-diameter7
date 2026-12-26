import D7.RowRecStarOrient

/-!
# Removing the known ordinary vertex factors at a single bare centre

The lit side retains its two ordinary entries. The head contributes
only in the selected entry, with its actual label and degree.
-/

noncomputable section
open DualNumber
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows)
open D7.Zero (pin increment sideJet commonSum typeSum centreSum baseSum posMark
  jetCore actual_side)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def rootLoad (t : Trunk.Side) := y^degree t*z^leaves t

lemma lit_profile (ht : leaves t≠0) :
    typeSum y z (State.types (n:=2) t)=rootLoad y z t+commonSum y z t := by
  have e (w : Trunk.Side) :
      typeSum y z (w.map fun b : Trunk.Limb => State.below 2 b).sum=commonSum y z w := by
    induction w using Multiset.induction_on with
    | empty => simp [typeSum,commonSum]
    | cons b w ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,D7.Zero.type_sum_add,D7.Zero.limb_sum,ih]
      simp [commonSum]
  change typeSum y z (State.label (n:=2) t ::ₘ (t.map fun b : Trunk.Limb => State.below 2 b).sum)=_
  rw [Trunk.side_level,←Multiset.singleton_add,D7.Zero.type_sum_add,e]
  simp [typeSum,Trunk.centreType,ht,rootLoad,degree]

lemma star_total (e : Single.One s t u v) :
    commonSum y z s+commonSum y z t+rootLoad y z t=
      commonSum y z u+commonSum y z v+rootLoad y z v := by
  have k := congrArg (typeSum y z) e.trees.types
  rw [D7.Zero.type_sum_add,D7.Zero.type_sum_add,D7.Zero.common_profile y z e.bare,
    D7.Zero.common_profile y z e.bare',lit_profile y z e.lit,lit_profile y z e.lit'] at k
  linear_combination k

lemma nonzero_limbs (s : Trunk.Side) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s i =
      State.tip (pin z) i ^ leaves s *
        State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) (Trunk.active s) i := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  have hz : State.message eps eps (pin y) (pin z) ((1+eps)*pin a) 2 (0:Trunk.Limb)=
      State.tip (pin z) := rfl
  conv => lhs; rw [←he]
  simp [State.upperThree,hz]

lemma active_common (s : Trunk.Side) : commonSum y z (Trunk.active s)=commonSum y z s := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  conv => rhs; rw [←he]
  simp [commonSum,baseSum,posMark,Trunk.label,Trunk.nil_row,D7.Zero.labelSum]

lemma active_jet (s : Trunk.Side) :
    sideJet y z a eps (D7.Zero.delta y) (Trunk.active s)=sideJet y z a eps (D7.Zero.delta y) s := by
  have he : Multiset.replicate (leaves s) 0+Trunk.active s=s := Trunk.split_null _
  have pc : D7.Zero.posStars (Trunk.active s)=D7.Zero.posStars s := by
    conv => rhs; rw [←he]
    simp [D7.Zero.posStars,Trunk.label,Multiset.mem_replicate]
  have pt : centreSum y z (Trunk.active s)=centreSum y z s := by
    conv => rhs; rw [←he]
    simp [centreSum,posMark,Trunk.label]
  funext i
  simp only [sideJet,zeroRows,Trunk.children_active,pc,pt]

def litInput (t : Trunk.Side) : Fin 3 → DualNumber K :=
  ![sideJet y z a eps (D7.Zero.delta y) t 0,pin (z^leaves t)*sideJet y z a eps (D7.Zero.delta y) t 1,0]

lemma actual_lit (hy : y≠0) (ht : leaves t≠0) (i : Fin 3) :
    State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) t i =
      increment (commonSum y z t) * litInput y z a t i := by
  have no : leaves (Trunk.active t)=0 :=
    Multiset.count_eq_zero.mpr (by simp [Trunk.active])
  rw [nonzero_limbs,actual_side y z a hy no,active_common,active_jet]
  rcases State.states i with rfl|rfl|rfl <;>
    simp [litInput,State.tip,zero_pow ht]
  ring

def starJoin (s t : Trunk.Side) :=
  State.joined eps eps (pin y) ((1+eps)*pin a)
    (sideJet y z a eps (D7.Zero.delta y) s) (litInput y z a t)

lemma actual_star (hy : y≠0) (hs : leaves s=0) (ht : leaves t≠0) :
    jetCore y z a s t = increment (commonSum y z s+commonSum y z t)*starJoin y z a s t := by
  change State.joined eps eps (pin y) ((1+eps)*pin a)
    (State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) s)
    (State.upperThree eps eps (pin y) (pin z) ((1+eps)*pin a) t)=_
  rw [funext (actual_side y z a hy hs),funext (actual_lit y z a hy ht),starJoin,
    State.joined,State.joined,D7.Zero.increment_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [State.transfer_scale]
  ring

lemma star_join_eq (e : Single.One s t u v) (hy : y≠0) (h : y+a=z*(1+a)) :
    increment (-rootLoad y z t)*starJoin y z a s t =
    increment (-rootLoad y z v)*starJoin y z a u v := by
  have he := D7.Zero.jet_core_eq e.trees h
  rw [actual_star _ _ _ hy e.bare e.lit,actual_star _ _ _ hy e.bare' e.lit'] at he
  apply (D7.Zero.increment_unit (commonSum y z s+commonSum y z t+rootLoad y z t)).mul_left_cancel
  conv => rhs; rw [star_total y z e]
  rwa [←mul_assoc,←mul_assoc,←D7.Zero.increment_add,←D7.Zero.increment_add,
    add_neg_cancel_right,add_neg_cancel_right]

end D7.RowRec
