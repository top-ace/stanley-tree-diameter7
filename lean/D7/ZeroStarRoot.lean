import D7.ZeroPrivateRegular
import D7.RowRecStarHead

/-!
# A real zero detecting a star leaf

Write T = -t and Z = 1+D. At t = Z each terminal factor
1-Z^i/t lies in [0,1), while for fixed t = 1/3 their product
tends to one as Z tends to zero. Each nonempty row therefore
has a zero with 0 < Z < t < 1/2.
-/

noncomputable section
open Topology Filter Set
namespace D7.Zero
open D7.Trunk D7.State

def shadeTerms (z t : ℝ) (c : Row) := (c.map fun i => 1-z^i/t).prod

def shade (z t : ℝ) (c : Row) := (1-t)-(1-z)*shadeTerms z t c

lemma shade_start (c : Row) (hc : ∀ i ∈ c, 0 < i) : shadeTerms 0 (1/3) c=1 := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms]
  | cons i c ih =>
    rw [shadeTerms,Multiset.map_cons,Multiset.prod_cons,←shadeTerms,
      zero_pow (hc i (Multiset.mem_cons_self ..)).ne',zero_div,sub_zero,one_mul]
    exact ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))

lemma shade_bounds {z t : ℝ} (hz : 0<z) (ht : z≤t) (hs : t<1/2)
    {c : Row} (hc : ∀ i ∈ c, 0 < i) :
    0≤shadeTerms z t c ∧ shadeTerms z t c≤1 ∧ (0<c.card → shadeTerms z t c<1) := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms]
  | cons i c ih =>
    obtain ⟨l,r,_⟩ := ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))
    have pos := hz.trans_le ht
    have h : z^i≤t := (pow_le_of_le_one hz.le (by linarith)
      (hc i (Multiset.mem_cons_self ..)).ne').trans ht
    have n := sub_nonneg.mpr ((div_le_one pos).mpr h)
    have m : 1-z^i/t<1 := sub_lt_self _ (by positivity)
    rw [shadeTerms,Multiset.map_cons,Multiset.prod_cons,←shadeTerms]
    have e := (mul_le_of_le_one_right n r).trans_lt m
    exact ⟨mul_nonneg n l,e.le,fun _ => e⟩

lemma shade_abs {z t : ℝ} (hz : 0<z) (ht : z≤t) (hs : t<1/2)
    {c : Row} (hc : validRow c) : |shade z t c|≤1-t := by
  obtain ⟨l,r,_⟩ := shade_bounds hz ht hs hc.2
  unfold shade
  rw [abs_le]
  have k : 0≤1-z := by linarith
  constructor
  · linarith [mul_le_of_le_one_right k r]
  linarith [mul_nonneg k l]

lemma shade_first (c : Row) : Continuous fun z => shadeTerms z (1/3) c := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms,continuous_const]
  | cons i c ih =>
    simp only [shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    exact (continuous_const.sub ((continuous_id.pow i).div_const _)).mul ih

lemma shade_second (c : Row) {z : ℝ} (hz : 0<z) :
    ContinuousOn (fun t => shadeTerms z t c) (Icc z (1/3)) := by
  induction c using Multiset.induction_on with
  | empty => simp [shadeTerms,continuousOn_const]
  | cons i c ih =>
    simp only [shadeTerms,Multiset.map_cons,Multiset.prod_cons]
    apply ContinuousOn.mul _ ih
    exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun t ht => (hz.trans_le ht.1).ne'))

theorem shade_root {c : Row} (hc : validRow c) :
    ∃ z t : ℝ, 0<z ∧ z<t ∧ t<1/2 ∧ shade z t c=0 := by
  have k : Continuous (fun z => shade z (1/3) c) :=
    continuous_const.sub ((continuous_const.sub continuous_id).mul (shade_first c))
  have e : shade 0 (1/3) c<0 := by
    rw [shade,shade_start c hc.2]
    norm_num
  have ev : ∀ᶠ z in 𝓝[>] (0:ℝ), shade z (1/3) c<0 :=
    (k.continuousAt.eventually_lt continuousAt_const e).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,he,hz,hz'⟩ := (ev.and (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 (1/3) from
    Ioo_mem_nhdsGT (by norm_num))).exists
  have hp : 0<shade z z c := by
    have h := (shade_bounds hz le_rfl (by linarith) hc.2).2.2 hc.1
    exact sub_pos.mpr (mul_lt_of_lt_one_right (by linarith) h)
  have co : ContinuousOn (fun t => shade z t c) (Icc z (1/3)) :=
    (continuousOn_const.sub continuousOn_id).sub (continuousOn_const.mul (shade_second c hz))
  obtain ⟨t,⟨l,r⟩,ht⟩ := intermediate_value_Icc' hz'.le co (show 0 ∈ Icc _ _ from ⟨he.le,hp.le⟩)
  exact ⟨z,t,hz,l.lt_of_ne (fun e => hp.ne' (e ▸ ht)),by linarith,ht⟩

end D7.Zero
