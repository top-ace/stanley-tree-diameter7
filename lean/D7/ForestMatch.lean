import D7.ZeroFiber
import D7.ZeroForest

/-!
# Match the weighted-forest normal forms to the two actual halves

One centre can be a leaf of the star centred at the other centre.
In particular, a one-edge component must keep the endpoints unordered.
-/
noncomputable section
open Polynomial
namespace D7.Trunk
open D7.Zero (Weights Forest Positive)

def zhead (s : Side) : Weights := if leaves s=0 then {degree s} else 0

def zside (s : Side) : Weights := zhead s + widths s

def onlyStar (s t : Side) : Forest :=
  if widths s=0 then .independent (zside s + widths t)
  else .single (widths t) (degree s) (widths s)

def twoHeads (s t : Side) : Forest :=
  if widths s=0 then .single 0 (degree t) (degree s ::ₘ widths t)
  else if widths t=0 then .single 0 (degree s) (degree t ::ₘ widths s)
  else .paired (degree s) (degree t) (widths s) (widths t)

def configuration (s t : Side) : Forest :=
  if leaves s=0 then
    if leaves t=0 then twoHeads s t else onlyStar s t
  else
    if leaves t=0 then onlyStar t s else .independent (widths s + widths t)

def nu (s t : Side) := Zero.matching (configuration s t)

def visible (s t : Side) :=
  Zero.rowWeights (degree s) (degree t) (children s).card (children t).card

lemma width_bound (s : Side) : (widths s).card ≤ (children s).card := by
  simp only [widths,zeroRows,Multiset.card_map]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

lemma width_pos_cons {s t : Side} (h : Alive s) : Positive (degree s ::ₘ widths t) := by
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hp
  · exact centre_positive h
  exact widths_positive t p hp

lemma wpos_add {a b : Weights} (ha : Positive a) (hb : Positive b) : Positive (a+b) := by
  intro p hp
  exact (Multiset.mem_add.mp hp).elim (ha p) (hb p)

lemma wpos_zero : Positive 0 := by simp [Positive]

lemma only_regular {s t : Side} (hs : Alive s) (W : Weights) : Zero.regular W (onlyStar s t) := by
  rw [onlyStar]
  split
  · apply wpos_add _ (widths_positive t)
    unfold zside
    apply wpos_add _ (widths_positive s)
    have hp : 0<degree s := centre_positive hs
    unfold zhead
    split <;> simp [Positive,hp]
  next h => exact ⟨widths_positive t,centre_positive hs,widths_positive s,h⟩

lemma configuration_regular {s t : Side} (hs : Alive s) (ht : Alive t) :
    Zero.regular (visible s t) (configuration s t) := by
  rw [configuration]
  split
  · split
    · rw [twoHeads]
      split
      · exact ⟨wpos_zero,centre_positive ht,width_pos_cons hs,Multiset.cons_ne_zero⟩
      next m =>
        split
        · exact ⟨wpos_zero,centre_positive hs,width_pos_cons ht,Multiset.cons_ne_zero⟩
        next n =>
          exact ⟨⟨centre_positive hs,widths_positive s,m⟩,⟨centre_positive ht,widths_positive t,n⟩,
            Zero.rows_visible m n (width_bound s) (width_bound t)⟩
    exact only_regular hs _
  split
  · exact only_regular ht _
  exact wpos_add (widths_positive s) (widths_positive t)

lemma config_pool (s t : Side) : Zero.weights (configuration s t)=zside s + zside t := by
  unfold configuration twoHeads onlyStar
  split_ifs <;>
    simp_all only [Zero.weights,Zero.bothWeights,zside,zhead,ite_true,ite_false,zero_add,add_zero,
      ←Multiset.singleton_add,Multiset.insert_eq_cons] <;> simp only [add_assoc,add_comm,add_left_comm]

lemma zswap (s t : Side) : zeroInv s t=zeroInv t s := by
  simp only [zeroInv,map_mul]
  ring

lemma only_code {s t : Side} (hs : leaves s=0) (ht : leaves t≠0) :
    Zero.code (onlyStar s t) = zeroInv s t := by
  by_cases m : widths s=0 <;>
    simp [onlyStar,m,Zero.code,zside,zhead,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,
      Zero.star] <;> ring

lemma two_code {s t : Side} (hs : leaves s=0) (ht : leaves t=0) :
    Zero.code (twoHeads s t)=zeroInv s t := by
  unfold twoHeads
  split
  next m =>
    simp [m,Zero.code,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,Zero.star]
    ring
  split
  next n =>
    simp [n,Zero.code,zeroInv,hs,ht,headTerm,Zero.head,Zero.factor,Zero.star]
    ring
  simp [Zero.code,Zero.double,zeroInv,headTerm,hs,ht]

lemma config_code (s t : Side) : Zero.code (configuration s t)=zeroInv s t := by
  by_cases a : leaves s=0
  · by_cases b : leaves t=0
    · simpa only [configuration,a,b,ite_true] using two_code a b
    simpa only [configuration,a,ite_true,ite_eq_right b] using only_code a b
  by_cases b : leaves t=0
  · rw [zswap]
    simpa only [configuration,b,ite_true,ite_eq_right a] using only_code b a
  simp [configuration,a,b,Zero.code,Zero.P_add,zeroInv,headTerm]

end D7.Trunk
