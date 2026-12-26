import D7.StateOrdinary

/-!
# A zero centre with no zero neighbours

In the third state the positive neighbours of the centre lose a
factor y on selection. A terminal below a positive child keeps
its weight, because it is not adjacent to that centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def starLit (y z : ℚ) (a : Tag) := labelsAt z a.2 + y^a.2.card*z^a.1/y
def thirdCost (y z : ℚ) (s : Side) :=
  labelsAt z (direct s) / y + ((positive s).map (starLit y z)).sum

lemma bright_neighbours {s : Side} (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    ∀ b ∈ s, Trunk.label b ≠ 0 := by
  intro b hb h
  have hn : b ≠ 0 := fun e => Multiset.count_eq_zero.mp hs (e ▸ hb)
  have hr : row b ≠ 0 := by
    intro e
    apply hn
    rw [simple_eq e,h,Multiset.replicate_zero]
  have hm : (row b).card ∈ widths s :=
    Multiset.mem_map.mpr ⟨row b,Multiset.mem_map.mpr
      ⟨b,Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hb,hr⟩,h⟩,rfl⟩,rfl⟩
  rw [hw] at hm
  exact Multiset.notMem_zero _ hm

lemma star_child (hy : 0 < y) {b : Limb} (h : Trunk.label b ≠ 0) :
    message tick tick (fixed y) (fixed z) (flow g 1) 2 b 2 =
      flow y (starLit y z (tag b)) := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below tick tick (fixed y) (fixed z) (flow g 1) b
  rw [three_limb _ _ _ _ _ hn]
  simp only [transfer,Matrix.cons_val_two]
  change fixed y * lowThree tick tick (fixed y) (fixed z) (flow g 1) b 0 +
    tick * lowThree tick tick (fixed y) (fixed z) (flow g 1) b 1 - _ = _
  rw [a,c,d,zero_pow h,zero_mul,mul_zero,sub_zero,terminal_jet,fixed_pow,fixed_pow,
    fixed,flow_mul,mul_one,zero_add,tick_increment hy.ne']
  simp [TrivSqZeroExt.fst_mul,fixed_fst,flow_fst,starLit,tag]

lemma star_cost_cons {b : Limb} (h : Trunk.label b ≠ 0) (s : Side) :
    thirdCost y z (b ::ₘ s) = starLit y z (tag b) + thirdCost y z s := by
  have hn : b ≠ 0 := by rintro rfl; exact h (by simp [Trunk.label])
  by_cases e : row b=0
  · simp [thirdCost,direct,active,labelsAt,positive,children,starLit,tag,hn,e]
    ring
  simp [thirdCost,direct,active,positive,children,h,hn,e,add_left_comm]

lemma star_input (hy : 0 < y) {s : Side} (h : ∀ b ∈ s, Trunk.label b ≠ 0) :
    varied y z g s 2 = flow (y^degree s) (thirdCost y z s) := by
  unfold varied
  induction s using Multiset.induction_on with
  | empty =>
    simp [upperThree,thirdCost,degree,active,direct,positive,children,labelsAt,flow_one]
  | cons b s ih =>
    have hb := h b (Multiset.mem_cons_self _ _)
    have hn : b ≠ 0 := by rintro rfl; exact hb (by simp [Trunk.label])
    have hd : degree (b ::ₘ s) = degree s+1 := by simp [degree,active,hn]
    rw [upper_cons,star_child y z g hy hb,ih (fun c hc => h c (Multiset.mem_cons_of_mem hc)),
      flow_mul,star_cost_cons y z hb,hd,pow_succ']

lemma varied_no_dark (hy : 0 < y) (hg : 0 < g) {s : Side}
    (hs : Trunk.leaves s = 0) (hw : widths s = 0) :
    varied y z g s 0 + tick * varied y z g s 1 =
      flow 1 (costs y z g s + y^degree s) := by
  have he : effective s = degree s := by
    rw [effective,direct_total,hw,Multiset.card_zero]
    omega
  rw [varied_positive y z g hy hg,positiveContribution,choiceWeight,hs,he,hw]
  simp [ratios,denoms]

end D7.State

