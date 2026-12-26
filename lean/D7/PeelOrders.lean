import D7.PeelHalves

/-!
# Half orders and their relation to the observed zero weights

Each surviving positive branch contributes its vertex and its terminals.
The total order of the two halves removes the terminals of the zero
isolates and adds back the two endpoints of the unique edge.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma posStars_cons (b : Limb) (s : Trunk.Side) :
    posStars (b ::ₘ s) = if label b = 0 then posStars s
      else Trunk.star (row b).card ::ₘ posStars s := by
  by_cases h : label b = 0 <;> simp [posStars,h]

lemma active_count (s : Trunk.Side) :
    degree s = (posStars s).card + (widths s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [degree,active,posStars,widths,zeroRows,children]
  | cons b s ih =>
    rw [posStars_cons,widths_cons]
    by_cases hb : b = 0
    · subst b
      simpa [degree,active,label] using ih
    have q : degree (b ::ₘ s) = degree s + 1 := by simp [degree,active,hb]
    by_cases hl : label b = 0 <;> simp [hb,hl,q] <;> omega

lemma cost_by_order (s : Trunk.Side) :
    belowCost s + 1 = rootOrder s + (widths s).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [belowCost,rootOrder,posStars,widths,zeroRows,children]
  | cons b s ih =>
    have e : belowCost (b ::ₘ s) = childCost b + belowCost s := by simp [belowCost]
    rw [e,childCost,rootOrder,posStars_cons,widths_cons]
    rw [rootOrder] at ih
    by_cases hb : b = 0
    · subst b
      simpa [label,row] using ih
    by_cases hl : label b = 0 <;>
      simp [hb,hl,starOrder,Trunk.star] <;> omega

lemma terminal_present {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    0 < terminalCount s := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero hs
  have ne : label b ≠ 0 := by
    intro eq
    have k : (row b).card ∈ widths s := Multiset.mem_map.mpr
      ⟨row b, Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨hb,eq⟩,rfl⟩,rfl⟩
    rw [hm] at k
    exact Multiset.notMem_zero _ k
  have hpos := Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2
  have mem : Trunk.star (row b).card ∈ posStars s := Multiset.mem_map.mpr
    ⟨b,Multiset.mem_filter.mpr ⟨(Multiset.mem_filter.mp hb).1,ne⟩,rfl⟩
  have hi : (row b).card ∈ (posStars s).map Multiset.card := Multiset.mem_map.mpr
    ⟨_,mem,by simp [Trunk.star]⟩
  exact hpos.trans_le (Multiset.le_sum_of_mem hi)

lemma central_long {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    degree s + 1 < rootOrder s := by
  have h := terminal_present hs hm
  rw [active_count,hm,Multiset.card_zero,root_order]
  omega

lemma many_deletions {s : Trunk.Side} (hs : Alive s) (hm : widths s = 0) :
    1 < unitU (withoutRoot s) := by
  rw [unit_without]
  exact one_lt_pow₀ (by norm_num) (terminal_present hs hm).ne'

def surplus (s t : Trunk.Side) :=
  terminalCount s + (posStars t).card + terminalCount t

lemma lateral_order {s t : Trunk.Side} {p : ℕ} (hm : widths s = {p}) :
    rootOrder s + rootOrder t = degree s + 1 + surplus s t := by
  rw [root_order,root_order,active_count,hm,Multiset.card_singleton,surplus]
  omega

lemma half_total {s t : Trunk.Side} {e : Placement} (h : OneZeroEdge s t e) :
    (firstHalf e).order + (secondHalf e).order + (isolates e).sum = positiveCount s t + 2 := by
  have a := cost_by_order s
  have b := cost_by_order t
  cases h with
  | central hs ht hm hn =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,centreHalf,isolates]
    rw [hm,Multiset.sum_zero] at a
    rw [hn,Multiset.sum_zero] at b
    omega
  | left hs hm ht =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,pairHalf,tipHalf,isolates]
    rw [hm,Multiset.sum_singleton] at a
    omega
  | right hs hm ht =>
    simp [positiveCount,sideCost,hs,ht,firstHalf,secondHalf,pairHalf,tipHalf,isolates]
    rw [hm,Multiset.sum_singleton] at b
    omega

lemma halves_readable {s t : Trunk.Side} {e : Placement} (hs : Alive s) (ht : Alive t)
    (h : OneZeroEdge s t e) : Readable (firstHalf e) ∧ Readable (secondHalf e) := by
  have hp {v : Trunk.Side} {p : ℕ} (hw : widths v = {p}) : 0 < p :=
    widths_positive v p (by simp [hw])
  cases h with
  | central _ _ hm hn =>
    have l := central_long hs hm
    have r := central_long ht hn
    exact ⟨centre_readable (by omega), centre_readable (by omega)⟩
  | left _ hm _ => exact ⟨pair_readable _ _,tip_readable (hp hm)⟩
  | right _ hm _ => exact ⟨pair_readable _ _,tip_readable (hp hm)⟩

theorem half_orders {s t u v : Trunk.Side} {e f : Placement} (m : Trunk.Match s t u v)
    (h : OneZeroEdge s t e) (h' : OneZeroEdge u v f) (hr : (isolates e).sum = (isolates f).sum) :
    ((firstHalf e).order = (firstHalf f).order ∧ (secondHalf e).order = (secondHalf f).order) ∨
    ((firstHalf e).order = (secondHalf f).order ∧ (secondHalf e).order = (firstHalf f).order) := by
  obtain ⟨a,b⟩ := halves_readable m.left m.right h
  obtain ⟨c,d⟩ := halves_readable m.left' m.right' h'
  have hi := upper_eq a b c d (edge_recover m h h' hr)
  unfold upperIndex at hi
  have e₁ := half_total h
  have e₂ := half_total h'
  have ee := positive_count_eq m
  omega

end D7.Zero
