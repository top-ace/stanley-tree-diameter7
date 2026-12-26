import D7.RowRecStarEnds

/-! # The positive head is fixed whenever its side has an isolate -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows centreType)
open D7.Zero (posStars)

variable {s t u v : Trunk.Side}

lemma EdgePoint.lit_identity (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (same : spoke t=spoke s) {y a : ℚ}
    (hy : y≠0) (hy' : y≠1) (ha : a≠0) (rule : y+a=3/2*(1+a))
    (reg : D7.Zero.RegularShares y a) :
    (1-y^degree s)*(tipCharge (3/2:ℚ) s-tipCharge (3/2:ℚ) u) +
    (y-1)*((3/2:ℚ)^leaves t-(3/2:ℚ)^leaves v)=0 := by
  have k := e.equation y (3/2) a hy hy' ha rule reg
  rw [e.lit_charge diff none,none,pow_zero,same] at k
  have regS : 1+a*y^spoke s≠0 := (reg _ (spoke_positive e.edge)).1
  apply mul_left_cancel₀ (mul_ne_zero regS (pow_ne_zero (spoke s) hy))
  unfold edgeInfo headCoefficient edgeValue at k
  linear_combination k

lemma EdgePoint.lit_impossible (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (same : spoke t=spoke s) : False := by
  have d := (e.short_lit diff none).2.1
  have l := e.lit_identity diff none same (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_two
  have r := e.lit_identity diff none same (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_quarter
  have big : (4:ℚ)≤2^degree s := by
    have high := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone d
    norm_num at high
    exact high
  have k : (1-(1/4:ℚ)^degree s) - (1-(2:ℚ)^degree s)*(1/4-1)≠0 :=
    ne_of_lt (by have : (0:ℚ)<(1/4:ℚ)^degree s := by positivity
                 linarith)
  apply mul_ne_zero k (two_label_ne diff)
  linear_combination (1-(1/4:ℚ)^degree s)*l-(1-(2:ℚ)^degree s)*r

lemma charge_large {p k : ℕ} (hp : 2≤p) (hk : 0<k) :
    headCoefficient (2:ℚ) 1 2 (2^p) 2 (2^k)<0 := by
  have big : (4:ℚ)≤2^p := by
    have high := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone hp
    norm_num at high
    exact high
  have high := high_pow hk
  have h : edgeValue (2:ℚ) (2^p) 1<0 := by unfold edgeValue;linarith
  rw [headCoefficient]
  exact add_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by norm_num)) (by linarith))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by norm_num))

lemma charge_small {p k : ℕ} (hp : 2≤p) (hk : 0<k) :
    headCoefficient (1/4:ℚ) (-5/2) (1/4) ((1/4)^p) (1/4) ((1/4)^k)<0 := by
  have small : (1/4:ℚ)^p≤1/16 := by
    have r := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4) (by norm_num)).antitone hp
    norm_num at r
    exact r
  have low := small_pow hk
  have h : 0<edgeValue (1/4:ℚ) ((1/4)^p) (-5/2) := by unfold edgeValue;linarith
  rw [headCoefficient]
  exact add_neg (mul_neg_of_pos_of_neg (mul_pos h (by norm_num)) (by linarith))
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by norm_num))

lemma opposite_equations {a b x y c d : ℚ} (ha : a<0) (hb : 0<b) (hx : x<0) (hy : y<0)
    (hd : d≠0) (l : a*c+d*x=0) (r : b*c+d*y=0) : False := by
  have h : b*x-a*y<0 := sub_neg.mpr ((mul_neg_of_pos_of_neg hb hx).trans
    (mul_pos_of_neg_of_neg ha hy))
  apply mul_ne_zero hd h.ne
  linear_combination b*l-a*r

lemma EdgePoint.bare_impossible (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (d : degree s=1) (r : spoke t=1) (hp : 2≤spoke s) (hk : 0<(posStars t).card) : False := by
  have h := e.equation 2 (3/2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_two
  have g := e.equation (1/4) (3/2) (-5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_quarter
  rw [e.short_bare d,d,r,pow_one,edgeInfo,mul_zero,zero_add,←mul_assoc] at h g
  exact opposite_equations (by apply mul_neg_of_pos_of_neg (by norm_num)
                               exact mul_neg_of_pos_of_neg (by positivity) (by norm_num))
    (by apply mul_pos (by norm_num);positivity) (charge_large hp hk) (charge_small hp hk)
    (two_label_ne diff) h g

theorem EdgePoint.head_label (e : EdgePoint s t u v) : leaves t=leaves v := by
  by_contra diff
  rcases e.small_cases diff with ⟨n,h⟩|⟨d,r,p,k⟩
  · exact e.lit_impossible diff n h
  exact e.bare_impossible diff d r p k

theorem StarData.mark (e : StarData s t u v) (ht : zeroRows t≠0) : centreType t=centreType v := by
  by_cases big : 2≤(zeroRows s).card
  · exact e.long_head ht big
  have ne := Multiset.card_pos.mpr e.present
  have edge : (zeroRows s).card=1 := by omega
  refine Prod.ext (e.head_degree ht) ?_
  change leaves t=leaves v
  by_cases many : 2≤(zeroRows t).card
  · exact (formal_unknown many (fun _ h => D7.Zero.zero_row_positive h)
      (star_single_factor e.toOne edge (e.count.symm.trans edge))).1
  have p := Multiset.card_pos.mpr ht
  exact EdgePoint.head_label ⟨e,edge,by omega⟩

end D7.RowRec
