import D7.StateAlternativeData

/-!
# Removing the common variation of the zero vertices

Multiply the normalized first variation by y. Each positive terminal
under a zero vertex of weight p contributes ratio(p) times its label
monomial. The additive sum of the biases is common by the known
multiset of zero weights.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (y z g : ℚ)

def darkTotal (z : ℚ) (r : ℕ → ℚ) (s : Side) :=
  ((zeroRows s).map fun c => r c.card * labelsAt z c).sum

def positiveLine (y z : ℚ) (r : ℕ → ℚ) (s : Side) :=
  y * labelsAt z (direct s) + darkTotal z r s +
    y^((direct s).card+1) * z^Trunk.leaves s * ((widths s).map r).prod

def alternativeLine (y z : ℚ) (r : ℕ → ℚ) (u w : Side) (j : Tag) :=
  y * labelsAt z j.2 + darkTotal z r w +
    r (degree u) * (labelsAt z (direct u) + y^j.2.card*z^j.1) +
    z^Trunk.leaves w * (r (degree u) * ((widths w).map r).prod)

def biases (y g : ℚ) (s : Row) := (s.map (bias y g)).sum

lemma bias_split (hy : 0 < y) (s : Side) :
    y * ((zeroRows s).map (darkScore y z g)).sum =
      y * biases y g (widths s) + darkTotal z (ratio y g) s := by
  rw [darkTotal,biases,widths,Multiset.map_map,←Multiset.sum_map_mul_left,
    ←Multiset.sum_map_mul_left,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  simp only [darkScore,Function.comp_def]
  field_simp

lemma read_positive (hy : 0 < y) {s : Side} (h : positive s = 0) :
    y * positiveContribution y z g s =
      y * biases y g (widths s) + positiveLine y z (ratio y g) s := by
  rw [positiveContribution,costs,choiceWeight,positiveLine,effective,h,
    Multiset.map_zero,Multiset.sum_zero,Multiset.card_zero,add_zero,add_zero,
    mul_add,mul_add,bias_split y z g hy,ratios,pow_succ]
  ring

variable {s t u w : Side} {j : Tag}

lemma read_zero (hy : 0 < y) (hg : 0 < g) (h : Alternative s t u w j) :
    y * zeroContribution y z g u =
      y * bias y g (degree u) + y * labelsAt z j.2 +
      ratio y g (degree u) * (labelsAt z (direct u) + y^j.2.card*z^j.1) := by
  rw [zeroContribution,costs,thirdCost,h.single,width_empty h.free,
    Multiset.map_zero,Multiset.sum_zero,Multiset.map_singleton,Multiset.sum_singleton,
    Multiset.map_singleton,Multiset.sum_singleton,litScore,starLit,ratio]
  have hp := normal_pos hy hg (degree u)
  unfold normal at hp ⊢
  field_simp
  ring

lemma read_other (hy : 0 < y) (h : Alternative s t u w j) :
    y * oppositeContribution y z g u w =
      y * biases y g (widths w) + darkTotal z (ratio y g) w +
      z^Trunk.leaves w * (ratio y g (degree u) * ((widths w).map (ratio y g)).prod) := by
  obtain ⟨d,p⟩ := bare_parts h.lone
  rw [oppositeContribution,costs,choiceWeight,d,p,Multiset.map_zero,Multiset.sum_zero,
    h.lone,pow_zero,one_mul,show labelsAt z 0 = 0 by simp [labelsAt],
    zero_add,zero_add,mul_add,bias_split y z g hy,ratios]
  field_simp

theorem first_variation (h : Alternative s t u w j)
    (hy : 0 < y) (hg : 0 < g) (he : y+g=z*(1+g)) :
    positiveLine y z (ratio y g) s + positiveLine y z (ratio y g) t =
      alternativeLine y z (ratio y g) u w j := by
  have e := congrArg (y * ·) (variation_eq y z g h.compare h.left h.right h.gone h.free
    h.kept hy hg he)
  simp only [mul_add,read_positive y z g hy h.first,read_positive y z g hy h.second,
    read_zero y z g hy hg h,read_other y z g hy h] at e
  have eq := congrArg (biases y g) h.widths_eq
  rw [biases,biases,Multiset.map_add,Multiset.sum_add,Multiset.map_cons,Multiset.sum_cons] at eq
  unfold alternativeLine
  unfold biases at e
  linear_combination e - y*eq

end D7.State

