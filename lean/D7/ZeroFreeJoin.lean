import D7.ZeroFreeSide

/-!
# The independent-moment invariant of the ordinary tree

The leading coefficient is obtained by closing the two open inputs
and then the retained-edge term. The factor involving both ordinary
inputs is the functional on their product, with a negative sign.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [CommRing K] (s : K) (μ : ℕ → K)

def closeValue (a : Trunk.Side) := s * fixedValue s μ a + Hub.functional μ (freeValue s μ a)

def leadingPair (a b : Trunk.Side) :=
  closeValue s μ a * closeValue s μ b +
  (s * (-(s+1)*fixedValue s μ a * fixedValue s μ b) -
    Hub.functional μ (freeValue s μ a * freeValue s μ b))

lemma free_close {p : Outer K} {n : ℕ} {v : K} {f : Polynomial K}
    (h : ScalarLead (special K p) n v) (k : SeriesLead (substitute s p) n f) :
    ScalarLead (freeFunctional s μ p) n (s*v + Hub.functional μ f) := by
  rw [free_apply]
  have e := h.left (C s)
  rw [dropE_C] at e
  exact e.add (lift_close μ k)

lemma paired_leading (hm : unitMoments μ) {a b : Trunk.Side} (h : BarePair a b) :
    ScalarLead (Hub.joined (freeFunctional s μ) (Hub.side (freeFunctional s μ) a)
      (Hub.side (freeFunctional s μ) b)) (terminalCount a + terminalCount b) (leadingPair s μ a b) := by
  obtain ⟨a₀,a₁⟩ := side_limits s μ hm h.1
  obtain ⟨b₀,b₁⟩ := side_limits s μ hm h.2
  rw [Hub.joined,leadingPair]
  apply Leading.add ((free_close s μ a₀ a₁).mul (free_close s μ b₀ b₁))
  have he : dropE K (special K (Hub.step (freeFunctional s μ))) = -(s+1) := by
    simp [free_special_step s μ hm]
  have hf : dropEx K (substitute s (Hub.step (freeFunctional s μ))) = -1 := by
    simp [free_ordinary_step s μ hm]
  have x := (a₀.left (special K (Hub.step (freeFunctional s μ)))).mul b₀
  have y := (a₁.left (substitute s (Hub.step (freeFunctional s μ)))).mul b₁
  rw [he] at x
  rw [hf,neg_one_mul,neg_mul] at y
  rw [←map_mul,←map_mul] at x y
  have hg := free_close s μ x y
  rw [map_neg,←sub_eq_add_neg] at hg
  exact hg

def momentWeight (a : Trunk.Side) := (-s)^(widths a).card
def jointWeight (a b : Trunk.Side) := (-s)^((widths a).card+(widths b).card-1)
def volumeFactor (a : Trunk.Side) := (-1:K)^(widths a).card * s^loadSize a
def centredMoment (a : Trunk.Side) := Hub.functional μ (defectProduct s μ a)

def freeInvariant (a b : Trunk.Side) :=
  meanProduct s μ a * meanProduct s μ b -
  momentWeight s a * centredMoment s μ a * meanProduct s μ b -
  momentWeight s b * meanProduct s μ a * centredMoment s μ b +
  jointWeight s a b * (centredMoment s μ a * centredMoment s μ b -
    Hub.functional μ (defectProduct s μ a * defectProduct s μ b))

lemma free_factor (a : Trunk.Side) :
    freeValue s μ a = C (volumeFactor s a * momentWeight s a) * defectProduct s μ a := by
  have e : (-1:K)^(widths a).card * (-s)^(widths a).card = s^(widths a).card := by
    rw [←mul_pow,neg_one_mul,neg_neg]
  rw [volumeFactor,momentWeight,mul_right_comm,e,freeValue]

lemma close_factor (a : Trunk.Side) :
    closeValue s μ a = volumeFactor s a * (s * meanProduct s μ a +
      momentWeight s a * centredMoment s μ a) := by
  rw [closeValue,free_factor,Hub.scalar,centredMoment]
  change s * (volumeFactor s a * meanProduct s μ a) + _ = _
  ring

lemma weight_step {a b : Trunk.Side} (h : 0 < (widths a).card+(widths b).card) :
    momentWeight s a * momentWeight s b = (-s)*jointWeight s a b := by
  rw [momentWeight,momentWeight,←pow_add,jointWeight,←pow_succ',Nat.sub_add_cancel h]

theorem leading_factor {a b : Trunk.Side} (h : 0 < (widths a).card+(widths b).card) :
    leadingPair s μ a b = -(s*(volumeFactor s a * volumeFactor s b))*freeInvariant s μ a b := by
  have e (u : Trunk.Side) : fixedValue s μ u = volumeFactor s u * meanProduct s μ u := rfl
  rw [leadingPair,close_factor,close_factor,e,e,free_factor,free_factor,mul_mul_mul_comm
    (a:=C (volumeFactor s a * momentWeight s a)),← map_mul,Hub.scalar,freeInvariant]
  linear_combination volumeFactor s a * volumeFactor s b *
    (centredMoment s μ a * centredMoment s μ b -
      Hub.functional μ (defectProduct s μ a * defectProduct s μ b)) * weight_step s h

lemma volume_match {a b c d : Trunk.Side} (m : Trunk.Match a b c d) (e : Aligned a b c d) :
    volumeFactor s a * volumeFactor s b = volumeFactor s c * volumeFactor s d := by
  simp only [volumeFactor,e.sizesA,e.sizesB]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (b:=s^loadSize c),←pow_add s,←pow_add s,
    load_invariant m e]

theorem free_invariant [IsDomain K] (hs : s ≠ 0) (hm : unitMoments μ)
    {a b c d : Trunk.Side} (m : Trunk.Match a b c d) (e : Aligned a b c d)
    (h : 0 < (widths a).card+(widths b).card) :
    freeInvariant s μ a b = freeInvariant s μ c d := by
  have h' : 0 < (widths c).card+(widths d).card := by rwa [←e.sizesA,←e.sizesB]
  have l := paired_leading s μ hm e.left
  have r := paired_leading s μ hm e.right
  rw [Hub.edge (freeFunctional s μ) m,pressure_invariant m e,leading_factor s μ h,
    volume_match s m e] at l
  rw [leading_factor s μ h'] at r
  have ne (u : Trunk.Side) : volumeFactor s u ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hs)
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero hs (mul_ne_zero (ne c) (ne d))))
    (l.unique X_ne_zero r)

end D7.Zero
