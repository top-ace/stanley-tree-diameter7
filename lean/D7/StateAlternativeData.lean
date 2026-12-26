import D7.StateAlternative

/-!
# Bookkeeping in the alternative configuration

The replacement child has one more terminal than the combined direct
terminal lists of the first tree. This follows from the zero weights
and the total terminal count. The total leaf labels are also fixed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {j : Tag}

lemma width_empty {s : Side} (h : widths s = 0) : zeroRows s = 0 :=
  Multiset.map_eq_zero.mp h

lemma tip_split (s : Side) :
    tips s = (zeroRows s).sum + ((positive s).map Prod.snd).sum := by
  rw [tips_eq,←split_children,Multiset.map_add,Multiset.sum_add,Multiset.map_map]
  simp

lemma child_leaf_sum (s : Side) :
    (((childData s).map childType).map Prod.snd).sum = ((positive s).map Prod.fst).sum := by
  rw [←split_children,Multiset.map_add,Multiset.map_add,Multiset.sum_add]
  simp [Multiset.map_map,Function.comp_def,childType,Multiset.map_const']

lemma dark_total (s : Side) : darkCount s = (widths s).sum := rfl

lemma dark_size (s : Side) : (zeroRows s).sum.card = (widths s).sum := by
  unfold widths
  generalize zeroRows s = c
  induction c using Multiset.induction_on with
  | empty => simp
  | cons b c ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,Multiset.card_add,ih]

lemma Alternative.widths_eq (h : Alternative s t u w j) :
    widths s + widths t = degree u ::ₘ widths w :=
  independent_weights h.compare h.left h.right h.gone h.free h.kept

lemma Alternative.degree_eq (h : Alternative s t u w j) :
    degree u = (direct u).card + 1 := by
  rw [direct_total,h.free,h.single,Multiset.card_singleton,Multiset.card_zero]
  omega

lemma Alternative.tip_eq (h : Alternative s t u w j) :
    direct s + (zeroRows s).sum + (direct t + (zeroRows t).sum) =
      direct u + j.2 + (zeroRows w).sum := by
  obtain ⟨d,p⟩ := bare_parts h.lone
  have e := h.compare.tips
  simp only [terminals,tip_split,h.first,h.second,h.single,width_empty h.free,d,p,
    Multiset.map_zero,Multiset.sum_zero,zero_add,add_zero,Multiset.map_singleton,
    Multiset.sum_singleton] at e
  exact e

lemma Alternative.size (h : Alternative s t u w j) :
    j.2.card = (direct s).card + (direct t).card + 1 := by
  have hc := congrArg Multiset.card h.tip_eq
  simp only [Multiset.card_add,dark_size] at hc
  have he := congrArg Multiset.sum h.widths_eq
  rw [Multiset.sum_add,Multiset.sum_cons,h.degree_eq] at he
  omega

lemma Alternative.labels (h : Alternative s t u w j) :
    Trunk.leaves s + Trunk.leaves t = Trunk.leaves w + j.1 := by
  have e := congrArg (fun k => (k.map Prod.snd).sum) h.compare.interior
  simp only [inner,centres,allChildren,Multiset.map_add,Multiset.sum_add,Multiset.map_singleton,
    Multiset.sum_singleton,child_leaf_sum,centreType,h.gone,h.first,h.second,h.single,
    (bare_parts h.lone).2,Multiset.map_zero,Multiset.sum_zero,add_zero,zero_add] at e
  exact e

lemma Alternative.terminal_sum (h : Alternative s t u w j) :
    (direct s).sum + (zeroRows s).sum.sum + ((direct t).sum + (zeroRows t).sum.sum) =
      (direct u).sum + j.2.sum + (zeroRows w).sum.sum := by
  simpa only [Multiset.sum_add] using congrArg Multiset.sum h.tip_eq

lemma Alternative.counts (h : Alternative s t u w j) :
    (widths s).sum + (widths t).sum = degree u + (widths w).sum := by
  simpa only [Multiset.sum_add,Multiset.sum_cons] using congrArg Multiset.sum h.widths_eq

lemma Alternative.count_pos (h : Alternative s t u w j) : 0 < (widths s).card := by
  have e := Multiset.card_pos.mpr h.compare.left
  rw [zero_child_count,h.first,Multiset.card_zero,add_zero] at e
  exact e

end D7.State

