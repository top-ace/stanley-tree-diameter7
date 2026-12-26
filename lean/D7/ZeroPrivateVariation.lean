import D7.ZeroPrivateScore

/-!
# The first variation with one common positive neighbour

The independent zero vertices have the private rows just recovered by
the single-head transform. Treating all private neighbours as terminals
leaves only two terms: the selected positive head and the excess weight
of the actual positive children at the zero centre.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (y z g : ℚ)

lemma isolated_cost (hy : 0<y) (hg : 0<g) (h : zeroRows s=0) :
    zeroContribution y z g s = bias y g (degree s) + plainTerms y z s +
      (rateRatio y g (degree s)-1)*centreSum y z s := by
  have hw : widths s=0 := by simp [widths,h]
  have hn := (normal_pos hy hg (degree s)).ne'
  rw [zeroContribution,regular_cost,star_cost y z h,h,hw,rateRatio,ratio]
  simp only [biases,jointCorrection,Multiset.map_zero,Multiset.sum_zero,add_zero]
  unfold normal at hn ⊢
  field_simp
  ring

lemma head_choice (hy : 0<y) (s t : Trunk.Side) :
    ratio y g (degree s)*choiceWeight y z g t/y =
      ((allZero s t).map (rateRatio y g)).prod*weightTerm y z t := by
  have e : degree t=effective t+(widths t).card := by rw [direct_total,effective];omega
  rw [allZero,Multiset.map_cons,Multiset.prod_cons,weightTerm,choiceWeight,e,pow_add,
    ratios,rateRatio]
  have k : ((widths t).map (rateRatio y g)).prod =
      ((widths t).map (ratio y g)).prod * (y⁻¹)^(widths t).card := by
    unfold rateRatio
    simp only [div_eq_mul_inv,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  rw [k,inv_pow]
  field_simp

def commonPrivate (s t : Trunk.Side) :=
  labelSum z (terminals s + terminals t) + typeValue y z (allLit s t) + biases y g (allZero s t)

lemma score_total (hy : 0<y) (hg : 0<g) (h : zeroRows s=0) (t : Trunk.Side) :
    zeroContribution y z g s + oppositeContribution y z g s t =
      commonPrivate y z g s t + dataScore y z (rateRatio y g) s t := by
  rw [isolated_cost y z g hy hg h,oppositeContribution,regular_cost,head_choice y z g hy,
    commonPrivate,label_sum_add,allLit,allZero,dataScore,plainTerms,plainTerms]
  have e : (centreType t).1=degree t := rfl
  simp only [typeValue,biases,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,
    Multiset.sum_add,weightTerm,e,show (centreType t).2=leaves t from rfl,allZero]
  ring

lemma Quiet.data_score (m : Quiet s t u v) (hy : 0<y) (hg : 0<g)
    (he : y+g=z*(1+g)) :
    dataScore y z (rateRatio y g) s t = dataScore y z (rateRatio y g) u v := by
  have a : Trunk.widths s=0 := by simp [Trunk.widths,m.empty]
  have b : Trunk.widths u=0 := by simp [Trunk.widths,m.empty']
  have e := perturbed_eq m.trees y z g hg he
  rw [zero_variation y z g hy hg m.bare a m.lit,zero_variation y z g hy hg m.bare' b m.lit',
    score_total y z g hy hg m.empty,score_total y z g hy hg m.empty',m.widths] at e
  have f := flow_inj (mul_pos hy (denoms_pos hy hg _)) e
  have h : commonPrivate y z g s t = commonPrivate y z g u v := by
    rw [commonPrivate,commonPrivate,m.trees.tips,m.all_lit,allZero,allZero,m.widths]
  rw [h] at f
  exact add_left_cancel f

def excessTypes (s : Trunk.Side) :=
  ((positive s).map fun j => (y^j.2.card-1)*z^j.1).sum

lemma centre_excessTypes (h : Seat.Isolated s) :
    centreSum y z s = labelSum z (privateList s) + excessTypes y z s := by
  rw [centre_explicit,private_split h,label_sum_add,add_assoc]
  apply congrArg
  unfold typeValue litKinds excessTypes labelSum
  rw [Multiset.map_map,Multiset.map_map,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i _
  simp [childType]
  ring

def visibleScore (r : ℕ → ℚ) (s t : Trunk.Side) :=
  (r (degree s)-1)*excessTypes y z s + (((allZero s t).map r).prod-1) * weightTerm y z t

lemma private_split_score (r : ℕ → ℚ) (h : Seat.Isolated s) (t : Trunk.Side) :
    dataScore y z r s t = jointCorrection z r (jointRows s t) + visibleScore y z r s t := by
  rw [dataScore,centre_excessTypes y z h,visibleScore,jointRows,jointCorrection,jointCorrection,
    Multiset.map_cons,Multiset.sum_cons,darkCorrection,private_size s h.1]
  ring

lemma Quiet.visible_score (m : Quiet s t u v) (ht : zeroRows t≠0) (hy : 0<y) (hg : 0<g)
    (he : y+g=z*(1+g)) :
    visibleScore y z (rateRatio y g) s t = visibleScore y z (rateRatio y g) u v := by
  have k := m.data_score y z g hy hg he
  rw [private_split_score y z _ m.left,private_split_score y z _ m.symm.left,
    (m.read ht).2] at k
  exact add_left_cancel k

end D7.Zero
