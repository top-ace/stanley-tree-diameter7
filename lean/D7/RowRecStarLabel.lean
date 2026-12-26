import D7.RowRecStarValue

/-!
# The positive head label in a long star

The possible two-spoke correction has a double zero, and its marked
neighbour difference contributes one further zero. The finite geometric
sum attached to the head has strictly positive slope at one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (formalZ posStars centreSum)
open Trunk (zeroRows widths degree leaves centreType)

variable {s t u v : Trunk.Side}

def powerSlope (k r : ℕ) := ∑ i∈Finset.range r, geo formalZ (k+1+i)
def slopeSize (k r : ℕ) := ∑ i∈Finset.range r, ((k+1+i:ℕ):ℚ)

lemma powerSlope_at (k r : ℕ) : AtValue 1 (powerSlope k r) (slopeSize k r) :=
  at_fin_sum _ _ _ fun _ _ => at_geo _

lemma slopeSize_pos (k : ℕ) {r : ℕ} (hr : 0<r) : 0<slopeSize k r :=
  Finset.sum_pos (fun _ _ => Nat.cast_pos.mpr (by omega))
    ⟨0,Finset.mem_range.mpr hr⟩

lemma powerSlope_eq (k r : ℕ) :
    formalZ^(k+1)*geo formalZ r-(r:HeadField)=(formalZ-1)*powerSlope k r := by
  rw [powerSlope,Finset.mul_sum,geo,Finset.mul_sum]
  simp only [geo_identity,pow_add formalZ (k+1),Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_one]

lemma at_load (s t u v : Trunk.Side) :
    AtValue (1:ℚ) (loadGap HeadField s t u v) (loadGap ℚ s t u v) :=
  ((at_natural _).add (at_natural _)).sub ((at_natural _).add (at_natural _))

lemma kill_at {x : HeadField} {a : ℚ} (h : AtValue 1 x a) (e : (formalZ-1)*x=0) : a=0 := by
  rw [(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr D7.Zero.formalZ_ne)] at h
  exact h.unique (at_zero _)

lemma value_on_long (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) :
    ∃ f : HeadField, ∃ a : ℚ, AtValue 1 f a ∧
      formalZ^(widths s).sum*(loadGap HeadField s t u v +
        (leaves t-leaves v:HeadField)*formalZ^((posStars t).card+1)*geo formalZ (widths t).card)+
      (formalZ-1)*f*(centreSum formalZ 1 s-centreSum formalZ 1 u)=0 := by
  have h := label_test formalZ e (D7.Zero.varY_ne _) formal_powers big (e.head_count ht)
  obtain ⟨f,a,hf,w⟩ := pick_div s ((zeroRows s).card-2) 2 big
  rw [secondPick,hf] at h
  refine ⟨f,a,w,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr D7.Zero.formalZ_ne)
  linear_combination h

theorem StarData.long_label (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) : leaves t=leaves v := by
  obtain ⟨f,a,hf,h⟩ := value_on_long e ht big
  let r := (widths t).card
  let k := (posStars t).card
  have dm := (at_natural (leaves t)).sub (at_natural (leaves v))
  have p := degree_base.pow (widths s).sum
  have q := head_difference e
  have z := (p.mul ((at_load s t u v).add
    ((dm.mul (degree_base.pow (k+1))).mul (at_geo r)))).add
    (((degree_base.sub (at_one 1)).mul hf).mul q)
  have e₀ := z.unique (by rw [h]; exact at_zero 1)
  simp only [one_pow,one_mul,mul_one,mul_zero,add_zero] at e₀
  have e₁ : loadGap HeadField s t u v+(leaves t-leaves v:HeadField)*r=0 := by
    have j := congrArg (algebraMap ℚ HeadField) e₀
    simpa only [loadGap,map_add,map_mul,map_sub,map_natCast,map_zero] using j
  have z₂ := (p.mul (dm.mul (powerSlope_at k r))).add (hf.mul q)
  have h₂ := kill_at z₂ (by
    rw [show (formalZ-1)*(_+_)=_ from mul_add _ _ _]
    rw [mul_left_comm (formalZ-1),mul_left_comm (formalZ-1),←powerSlope_eq]
    unfold k r
    linear_combination h - formalZ^(widths s).sum * e₁)
  rw [one_pow,one_mul,mul_zero,add_zero] at h₂
  have hr : 0<r := by unfold r;rw [Trunk.zero_widths];exact Multiset.card_pos.mpr ht
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    ((mul_eq_zero.mp h₂).resolve_right (slopeSize_pos _ hr).ne'))

theorem StarData.long_head (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) : centreType t=centreType v :=
  Prod.ext (e.head_degree ht) (e.long_label ht big)

end D7.RowRec
