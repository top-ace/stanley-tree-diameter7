import D7.StateTraceWeight

/-!
# Both centres have positive children

Only the case of one affected centre needs an extra label. Subtract
the terminal-size weighted sum from the effective-degree weighted sum
of the ordinary types. The unmarked centre has a nonzero multiplier,
namely its positive child count times the selected-share derivative.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

lemma SameHead.count (h : SameHead s u) : (positive s).card = (positive u).card := by
  have k := h.1
  rw [effective,effective,h.2] at k
  exact Nat.add_left_cancel k

lemma SameHead.parallel (h : SameHead s u) (e : zeroRows s = zeroRows u) : Parallel s u :=
  ⟨h.1,congrArg Multiset.card h.2,e⟩

lemma Window.parallel (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    Parallel s u ∧ Parallel t w := by
  rcases m.heads hs ht with ⟨a,f⟩|⟨a,f⟩
  · exact ⟨a.parallel k.dark,f.parallel (b.trans c.symm)⟩
  have e : (positive s).card = (positive u).card := by
    have hd := Multiset.card_pos.mpr d
    have i := a.count
    have j := f.count
    rcases branching_centres m.compare with ⟨l,_⟩|⟨l,_⟩
    · have r := l.1
      rw [zero_child_count,zero_child_count,zero_widths,zero_widths,k.dark] at r
      omega
    have r := l.1
    rw [zero_child_count,zero_child_count,zero_widths,zero_widths,c,Multiset.card_zero] at r
    omega
  have g := k.rate
  have i := a.count
  have j := f.count
  have h := f.1.trans (g.symm.trans a.1)
  refine ⟨⟨g,?_,k.dark⟩,⟨h,?_,b.trans c.symm⟩⟩ <;> unfold effective at * <;> omega

def ordinaryWeight (s : Side) := ((ordinaryTypes s).map typeWeight).sum

lemma ordinary_weight_pair (m : Window s t u w) :
    ordinaryWeight s + ordinaryWeight t = ordinaryWeight u + ordinaryWeight w := by
  have e := congrArg (fun l => (l.map typeWeight).sum) (ordinary_eq m.compare m.lit)
  simpa only [twoSides,Multiset.map_add,Multiset.sum_add,ordinaryWeight] using e

lemma free_rate (h : zeroRows s = 0) : Trunk.degree s = effective s := by
  rw [direct_total,zero_widths,h,Multiset.card_zero,zero_add,effective,add_comm]

lemma free_difference (h : zeroRows s = 0) :
    ordinaryWeight s - sideWeight s =
      weightSlope (effective s) * (positive s).card * Trunk.leaves s := by
  rw [ordinaryWeight,ordinaryTypes,ite_eq_left h,Multiset.map_add,Multiset.sum_add,
    Multiset.map_singleton,Multiset.sum_singleton,Multiset.map_map,typeWeight,
    show centreType s = (Trunk.degree s,Trunk.leaves s) from rfl,free_rate h,sideWeight]
  simp only [effective,Nat.cast_add]
  ring

lemma affected_difference (h : zeroRows s ≠ 0) :
    ordinaryWeight s - sideWeight s =
      -(weightSlope (effective s) * (direct s).card * Trunk.leaves s) := by
  rw [ordinaryWeight,ordinaryTypes,ite_eq_right h,zero_add,Multiset.map_map,sideWeight]
  ring

lemma Window.unmarked_label (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    Trunk.leaves t = Trunk.leaves w := by
  obtain ⟨a,g⟩ := m.parallel hs ht k d b c
  have eq : ordinaryWeight s - sideWeight s + (ordinaryWeight t - sideWeight t) =
      ordinaryWeight u - sideWeight u + (ordinaryWeight w - sideWeight w) := by
    linear_combination ordinary_weight_pair m - m.weight a g
  have n : (positive t).card = (positive w).card := by
    have e := g.rate
    rw [effective,effective,g.size] at e
    exact Nat.add_left_cancel e
  have de : zeroRows u ≠ 0 := by rw [←k.dark]; exact d
  rw [affected_difference d,affected_difference de,free_difference b,free_difference c,
    k.head,k.rate,a.size,←g.rate,←n,add_right_inj] at eq
  exact Nat.cast_injective (R:=ℚ) (mul_left_cancel₀ (mul_ne_zero (weightSlope_ne m.et)
    (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr ht).ne')) eq)

lemma Window.single_active_pair (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    allChildren s t = allChildren u w := by
  have e := (m.parallel hs ht k d b c).2
  have g : Matched t w := ⟨m.unmarked_label hs ht k d b c,e.rate,e.dark⟩
  apply m.known hs ht
  rw [centres,centres,k.centre,g.centre]

lemma active_asymmetric (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) :
    allChildren s t = allChildren u w := by
  have g : Window s t u w := ⟨m,h,active_rate hs,active_rate ht⟩
  rcases single_match m h d b with ⟨a,c⟩|⟨a,c⟩
  · exact g.single_active_pair hs ht a d b c
  exact (g.swap.single_active_pair hs ht a d b c).trans (add_comm _ _)

theorem both_active (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    allChildren s t = allChildren u w := by
  by_cases d : zeroRows s=0 <;> by_cases b : zeroRows t=0
  · exact active_balanced m h hs ht (by simp [d,b])
  · exact (add_comm _ _).trans
      (active_asymmetric (Zero.exchange_left m) ⟨h.2,h.1⟩ ht hs b d)
  · exact active_asymmetric m h hs ht d b
  exact active_balanced m h hs ht (by simp [d,b])

end D7.State
