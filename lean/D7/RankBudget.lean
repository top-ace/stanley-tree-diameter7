import D7.FullCost
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Both dimension bounds for first differences

V is the space of linear functionals on the span of the coefficient
vectors. Evaluating on all nonzero positions gives an injective map.
The polynomial form of the second bound retains the full dimension,
including a possible zero numerator at individual positions.
-/

noncomputable section
open Module Matrix Polynomial
namespace D7.Rank

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {s d : ℕ}

lemma vandermonde_zero (x w : Fin s → ℚ) (hx : Function.Injective x)
    (mom : ∀ i : Fin s, ∑ j, x j ^ i.val * w j = 0) : w=0 := by
  have hu : IsUnit (vandermonde x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero,
      det_vandermonde_ne_zero_iff]
    exact hx
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [mulVec_zero]
  funext i
  simpa only [mulVec,dotProduct,transpose_apply,vandermonde_apply,Pi.zero_apply] using mom i

lemma tail_injective {r : ℕ} (x : Fin (d+r) → ℚ) (hx : Function.Injective x)
    (S : V →ₗ[ℚ] (Fin (d+r) → ℚ)) (hs : Function.Injective S)
    (mom : ∀ v i, i<d → ∑ j, x j ^ i * S v j = 0) :
    Function.Injective (fun v => fun j : Fin r => S v (Fin.natAdd d j)) := by
  intro v w same
  let y : Fin d → ℚ := x ∘ Fin.castAdd r
  let a : Fin d → ℚ := fun j => S (v-w) (Fin.castAdd r j)
  have h0 (j : Fin r) : S (v-w) (Fin.natAdd d j) = 0 := by
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    exact congrFun same j
  have hy : Function.Injective y := hx.comp (Fin.castAdd_injective d r)
  have hz : a=0 := by
    apply vandermonde_zero y a hy
    intro i
    have he := mom (v-w) i.val i.isLt
    rw [Fin.sum_univ_add] at he
    simpa only [a,y,Function.comp_apply,h0,mul_zero,Finset.sum_const_zero,add_zero] using he
  apply sub_eq_zero.mp
  apply hs
  rw [map_zero]
  funext j
  refine Fin.addCases (motive:=fun i => S (v-w) i = (0:Fin (d+r) → ℚ) i)
    (fun i => ?_) h0 j
  exact congrFun hz i

theorem positions (x : Fin s → ℚ) (hx : Function.Injective x)
    (S : V →ₗ[ℚ] (Fin s → ℚ)) (hs : Function.Injective S)
    (mom : ∀ v i, i<d → ∑ j, x j ^ i * S v j = 0)
    (pos : 0 < finrank ℚ V) : d + finrank ℚ V ≤ s := by
  have lt : d<s := by
    by_contra! hle
    have zero (v : V) : S v=0 := vandermonde_zero x (S v) hx
      (fun i => mom v i.val (lt_of_lt_of_le i.isLt hle))
    let T : V →ₗ[ℚ] (Fin 0 → ℚ) := 0
    have ht : Function.Injective T := fun {v w} _ => hs ((zero v).trans (zero w).symm)
    have := LinearMap.finrank_le_finrank_of_injective ht
    simp only [Module.finrank_pi,Fintype.card_fin] at this
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  let T : V →ₗ[ℚ] (Fin r → ℚ) := {
    toFun := fun v j => S v (Fin.natAdd d j)
    map_add' := by intros; funext j; simp
    map_smul' := by intros; funext j; simp }
  have hT : Function.Injective T := tail_injective x hx S hs mom
  have h := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_pi,Fintype.card_fin] at h
  omega

theorem multiples (U : ℚ[X]) (hu : U≠0)
    (F : V →ₗ[ℚ] ℚ[X]) (hf : Function.Injective F)
    (div : ∀ v, U ∣ F v) (deg : ∀ v, (F v).natDegree ≤ d)
    (pos : 0 < finrank ℚ V) :
    U.natDegree + finrank ℚ V ≤ d+1 := by
  choose f eq using div
  let L : V →ₗ[ℚ] ℚ[X] := {
    toFun := f
    map_add' := by
      intro x y
      apply mul_left_cancel₀ hu
      rw [mul_add,←eq,←eq,←eq,map_add]
    map_smul' := by
      intro c v
      apply mul_left_cancel₀ hu
      change U * f (c • v) = U * (c • f v)
      rw [mul_smul_comm,←eq,←eq,map_smul] }
  let k := d+1-U.natDegree
  have range (v : V) : L v ∈ degreeLT ℚ k := by
    change f v ∈ degreeLT ℚ k
    by_cases h : f v=0
    · rw [h]
      exact Submodule.zero_mem _
    have hdeg := deg v
    rw [eq,natDegree_mul hu h] at hdeg
    rw [mem_degreeLT,←natDegree_lt_iff_degree_lt h]
    unfold k
    omega
  let R := (degreeLTEquiv ℚ k).toLinearMap.comp (L.codRestrict _ range)
  have hi : Function.Injective R := by
    intro x y h
    have he := (degreeLTEquiv ℚ k).injective h
    have same : f x = f y := congrArg Subtype.val he
    apply hf
    rw [eq,eq,same]
  have lim := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Fintype.card_fin] at lim
  unfold k at lim
  omega

/-- Apply the dimension estimate before specializing to a scalar
numerator. The cross equation at every projected direction supplies
the same common divisor, regardless of cancellations at some sizes. -/
theorem degree_budget {D Q U : ℚ[X]} {b : ℚ}
    (hD : D.Monic) (hu : U ≠ 0) (hb : b ≠ 0) (hQ : U ∣ Q)
    (N : V →ₗ[ℚ] ℚ[X]) (hj : V →ₗ[ℚ] ℚ) (Z : V → ℚ[X])
    (hn : Function.Injective N) (hd : ∀ v, (N v).natDegree < D.natDegree)
    (hz : ∀ v, U ∣ Z v)
    (cross : ∀ v, N v * (Q-C b) = D * (C (b*hj v) - Z v))
    (pos : 0 < finrank ℚ V) :
    U.natDegree + finrank ℚ V ≤ D.natDegree+1 := by
  let F : V →ₗ[ℚ] ℚ[X] := {
    toFun := fun v => N v + C (hj v) * D
    map_add' := by
      intro x y
      rw [map_add,map_add,map_add,add_mul]
      ring
    map_smul' := by
      intro x y
      simp only [map_smul,RingHom.id_apply,smul_eq_mul,map_mul,smul_eq_C_mul]
      ring }
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    by_contra ne
    have n : N v ≠ 0 := by
      intro he
      exact ne (hn (he.trans (map_zero N).symm))
    exact Low.projected_nonzero hD n (hd v) (hj v) h
  exact multiples U hu F hi (fun v => Low.projected_divisibility hb hQ (hz v) (cross v))
    (fun v => Low.projected_degree (hd v) (hj v)) pos

end D7.Rank
