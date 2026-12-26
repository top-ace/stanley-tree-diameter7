import D7.RowRecEdgeMiddle

/-!
# Triangular rank tests for simultaneous quadratic changes

A direction supplies a vector of the projection space. A polarization
is the difference of three such vectors. For each family of first
detection indices the resulting triangular system is independent.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def coordBoth (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) :=
  coordLeft F G p+coordRight F G p

def polarForm (H : Directions) (p i : ℕ) (z : Vector) :=
  H (reciprocalPower i+z) p-H (reciprocalPower i) p-H z p

def polarTest (F G : Directions) (i : ℕ) (z : Vector) : projections F G :=
  point F G (reciprocalPower i+z)-point F G (reciprocalPower i)-point F G z

def halfTest (H : Directions) (p : ℕ) : Prop :=
  ∃ d, 0<d ∧ 2*d=p ∧ (∀ i, i<d → ∀ z, polarForm H p i z=0) ∧
    ∃ z, polarForm H p d z≠0

lemma point_value (F G : Directions) (p : ℕ) (z : Vector) :
    coordBoth F G p (point F G z)=(F+G) z p := rfl

lemma polar_value (F G : Directions) (p i : ℕ) (z : Vector) :
    coordBoth F G p (polarTest F G i z)=polarForm (F+G) p i z := by
  rw [polarTest,map_sub,map_sub,point_value,point_value,point_value]; rfl

variable {L M : Multiset ℕ} {F G : Directions} {h : ℕ}

theorem Family.triangular (e : Family L M h F G) (S : Finset ℕ)
    (tests : ∀ p∈S, ∃ v : projections F G, coordBoth F G p v≠0 ∧
      ∀ q∈S, p<q → coordBoth F G q v=0) : S.card≤rho F G := by
  choose v hv using fun p : S => tests p.val p.property
  have independent : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    by_contra ne
    let T : Finset S := Finset.univ.filter (fun j => a j≠0)
    have ht : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
    let m := T.max' ht
    have hm : m ∈ T := Finset.max'_mem _ _
    have h₀ := congrArg (coordBoth F G m.val) ha
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem m (Finset.mem_univ _),map_smul,smul_eq_mul] at h₀
    · exact mul_ne_zero (Finset.mem_filter.mp hm).2 (hv m).1 h₀
    · intro j _ hj
      rw [map_smul]
      by_cases hn : a j=0
      · rw [hn,zero_smul]
      have le : j≤m := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      have lt : j.val<m.val := lt_of_le_of_ne le (fun eq => hj (Subtype.ext eq))
      rw [(hv j).2 m.val m.property lt,smul_zero]
  let _ := Module.Finite.of_injective _ e.injective_combined
  simpa only [Fintype.card_coe,rho] using independent.fintype_card_le_finrank

theorem Family.half_rank (e : Family L M h F G) (S : Finset ℕ)
    (all : ∀ p∈S, halfTest (F+G) p) : S.card≤rho F G := by
  apply e.triangular S
  intro p hp
  obtain ⟨d,_,hd,_,z,hz⟩ := all p hp
  refine ⟨polarTest F G d z,by rwa [polar_value],?_⟩
  intro q hq lt
  obtain ⟨k,_,hk,low,_⟩ := all q hq
  rw [polar_value,low d (by omega)]

lemma convert_half {H : Directions} {p : ℕ} {W U : Side} {a : ℚ} (ha : a≠0)
    (eq : ∀ z, H z p=a*quadraticChange W U z) (det : halfDetected W U p) :
    halfTest H p := by
  have he (i : ℕ) (z : Vector) :
      polarForm H p i z=(a*2)*bilinearChange W U (reciprocalPower i) z := by
    rw [polarForm,eq,eq,eq,mul_assoc,bilinear_identity,mul_sub,mul_sub]
  obtain ⟨d,hd,half,low,z,nz⟩ := det
  refine ⟨d,hd,half,fun i hi v => ?_,z,?_⟩
  · rw [he,low i hi,mul_zero]
  · rw [he]
    exact mul_ne_zero (mul_ne_zero ha (by norm_num)) nz

end D7.RowRec
