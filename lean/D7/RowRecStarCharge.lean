import D7.RowRecStarHead

/-!
# Marking the positive centre when there are no isolated rows

With an isolated row the positive head has already been determined.
Otherwise its contribution to the first variation is a single extra
term in the list of neighbours of the zero centre.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows centreType)
open D7.Zero (plain chosen rowWeight phi psi centreSum typeValue neighbours residualSum)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def markedHeads (s t : Trunk.Side) :=
  if zeroRows t=0 then centreType t ::ₘ neighbours s else neighbours s

def starLoad (s t : Trunk.Side) :=
  typeValue y z (markedHeads s t) + rowWeight z (psi y) s

def rawStar (s t : Trunk.Side) :=
  plain y a s * rowWeight z (phi y a) s + a*chosen y s*starLoad y z s t

def rawPole (s t : Trunk.Side) :=
  rawStar y z a s t + starWeight y a s*rowWeight z (phi y a) t

lemma regular_plain (reg : D7.Zero.RegularShares y a) (s : Trunk.Side) :
    plain y a s ≠ 0 := by
  rw [plain,D7.Zero.offWeight,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  exact (reg _ (Trunk.widths_positive s _ hp)).1 e

lemma star_extra (s t : Trunk.Side) :
    starLoad y z s t = rowWeight z (phi y a) s+residualSum y z a s+
      if zeroRows t=0 then headEntry y z t else 0 := by
  rw [starLoad,←D7.Zero.split_sum,D7.Zero.centre_value,markedHeads]
  split
  · next h =>
      have hw : widths t=0 := by simp [widths,h]
      rw [typeValue,Multiset.map_cons,Multiset.sum_cons,←D7.Zero.typeValue,
        headEntry,show (centreType t).1=degree t from rfl,show (centreType t).2=leaves t from rfl,
        D7.Zero.active_count,hw,Multiset.card_zero,add_zero]
      ring
  rw [add_zero]

lemma star_charge (s t : Trunk.Side) :
    rawPole y z a s t =
      (plain y a s+a*chosen y s)*summedLabels y z a s t +
      a*chosen y s*residualSum y z a s + a*chosen y s*
        (if zeroRows t=0 then headEntry y z t else 0) := by
  rw [rawPole,rawStar,star_extra y z a,starWeight,summedLabels]
  ring

lemma StarData.no_other (e : StarData s t u v) (ht : zeroRows t=0) : zeroRows v=0 := by
  rw [←Multiset.card_eq_zero,←e.other_count,ht,Multiset.card_zero]

lemma StarData.raw_eq (e : StarData s t u v) (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) : rawPole y z a s t=rawPole y z a u v := by
  have k := raw_comparison y z a e hy rule reg
  have ps : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have cs : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  rw [star_charge,star_charge,←ps,←cs]
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy'.symm) (regular_plain y a reg t))
  by_cases ht : zeroRows t=0
  · have hw : widths t=0 := by simp [widths,ht]
    have sp : slotValue y (plain y a s) (a*chosen y s) (plain y a t) (isoProduct y a t)
        (widths t).card = (1-y)*plain y a t*(a*chosen y s) := by
      simp only [slotValue,plain,D7.Zero.offWeight,isoProduct,hw,Multiset.map_zero,Multiset.prod_zero,
        Multiset.card_zero,pow_zero]
      ring
    rw [sp] at k
    rw [ite_eq_left ht,ite_eq_left (e.no_other ht)]
    linear_combination k
  have hv : zeroRows v≠0 := fun h => ht (e.reversed.no_other h)
  have eq : headEntry y z t=headEntry y z v := by
    rw [headEntry,headEntry,e.head_count ht,show leaves t=leaves v from congrArg Prod.snd (e.mark ht)]
  rw [eq,sub_self,zero_mul,add_zero] at k
  rw [ite_eq_right ht,ite_eq_right hv]
  linear_combination k

end D7.RowRec
