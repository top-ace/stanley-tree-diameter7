import D7.StateDeepRecover
import D7.QuietOne

/-!
# The missing part of the two head intervals

Subtract the interval observation from the two complete type
intervals. Only the tail at the active centre remains. That tail
cannot contain the smaller original centre label, because this
centre has at least one zero child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (form curve merge group)

def fullSpan (k : Kind) := spanCost k.2 k.1
def spanTail (s : Side) :=
  fullSpan (centreType s)-spanCost (Trunk.leaves s) (zeroRows s).card

variable {s t u v : Side} {i : ℕ}

lemma side_degree (s : Side) : Trunk.degree s=(zeroRows s).card+effective s := by
  rw [direct_total,zero_widths,effective]
  omega

lemma zero_tail (h : effective s=0) : spanTail s=0 := by
  rw [spanTail,fullSpan,show (centreType s).1 = Trunk.degree s from rfl,
    show (centreType s).2=Trunk.leaves s from rfl,side_degree,h,add_zero,sub_self]

lemma tail_zero (h : zeroRows s≠0) (k : i≤Trunk.leaves s) :
    (spanTail s).coeff i = 0 := by
  rw [spanTail,fullSpan,show (centreType s).1 = Trunk.degree s from rfl,
    show (centreType s).2=Trunk.leaves s from rfl,side_degree,
    spanCost,spanCost,Finset.sum_range_add,add_sub_cancel_left,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  have r := Multiset.card_pos.mpr h
  rw [curve,coeff_X_pow,ite_eq_right (by omega)]

lemma Singular.full_spans (m : Singular s t u v) :
    fullSpan (centreType s)+fullSpan (centreType t) =
      fullSpan (centreType u)+fullSpan (centreType v) := by
  have h := congrArg (fun l => (l.map fullSpan).sum) m.heads
  simpa only [centres,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton] using h

lemma Singular.tail (m : Singular s t u v) (d : direct t=direct v) :
    form curve (unpadded t).sum+spanTail t=form curve (unpadded v).sum+spanTail v := by
  have a := span_total m.compare m.lit
  have b := m.full_spans
  have c := congrArg (form curve) m.terminal_sum
  simp only [span_form,d] at c
  have e := zero_tail m.es
  have f := zero_tail m.eu
  unfold spanTail at e f ⊢
  unfold spanValue at a
  linear_combination c-a+b-e+f

lemma Singular.low (m : Singular s t u v) (d : direct t=direct v)
    (ht : i≤Trunk.leaves t) (hv : i≤Trunk.leaves v) :
    (unpadded t).sum.count i=(unpadded v).sum.count i := by
  have a := congrArg (fun p : Uni => p.coeff i) (m.tail d)
  rw [coeff_add,coeff_add,tail_zero m.dt ht,tail_zero m.inverse.dt hv,
    add_zero,add_zero,RowRec.form_coeff,RowRec.form_coeff] at a
  exact Nat.cast_injective a

lemma Singular.lowest (m : Singular s t u v) (d : direct t=direct v) :
    (unpadded t).sum.count (min (Trunk.leaves s) (Trunk.leaves t)) =
      (unpadded v).sum.count (min (Trunk.leaves s) (Trunk.leaves t)) := by
  have h : Trunk.leaves v ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  rcases (show Trunk.leaves v=Trunk.leaves s ∨ Trunk.leaves v=Trunk.leaves t by simpa using h)
    with e|e
  · exact m.low d (min_le_right _ _) (by rw [e]; exact min_le_left _ _)
  exact m.low d (min_le_right _ _) (by rw [e]; exact min_le_right _ _)

lemma Singular.pair_labels (m : Singular s t u v) :
    (Trunk.leaves u=Trunk.leaves s ∨ Trunk.leaves u=Trunk.leaves t) ∧
    (Trunk.leaves v=Trunk.leaves s ∨ Trunk.leaves v=Trunk.leaves t) := by
  have h : Trunk.leaves u ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  have k : Trunk.leaves v ∈ ({Trunk.leaves s,Trunk.leaves t} : Row) := by rw [m.labels];simp
  simpa using And.intro h k

end D7.State
