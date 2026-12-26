import D7.PowerSums
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Sigma

/-!
# Recovering formal power sums from all finite palettes

Give several colours the same rational weight. The multiplicities
are initially arbitrary natural numbers. Polynomial identity extends
them to rationals and a finite Vandermonde matrix then realizes every
required list of moments, including index zero if it occurs.
-/

noncomputable section
open MvPolynomial
namespace D7.Palette

def moment {ι : Type} [Fintype ι] (w : ι → ℚ) (j : ℕ) := ∑ i, w i ^ j
def sign (j : ℕ) : ℚ := (-1)^(j-1)

def probe {ι : Type} [Fintype ι] (w : ι → ℚ) : Power.Ring →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (fun j => sign j * moment w j)

def node {n : ℕ} (i : Fin n) : ℚ := (i.val:ℚ)+1

def coordinates {n : ℕ} (w : Fin n → ℚ) (j : ℕ) :=
  sign j * ∑ i, node i ^ j * w i

def interpolate (n : ℕ) : Power.Ring →+* MvPolynomial (Fin n) ℚ :=
  eval₂Hom (Int.castRingHom _) (fun j =>
    C (sign j) * ∑ i : Fin n, C (node i ^ j) * X i)

lemma substitution {n : ℕ} (w : Fin n → ℚ) :
    (eval w).comp (interpolate n) =
      eval₂Hom (Int.castRingHom ℚ) (coordinates w) := by
  apply ringHom_ext' (RingHom.ext_int _ _)
  intro i
  simp only [RingHom.comp_apply,interpolate,eval₂Hom_X',map_mul,map_sum,eval_C,eval_X,coordinates]

lemma repeated {n : ℕ} (m : Fin n → ℕ) :
    (eval (fun i => (m i:ℚ))).comp (interpolate n) =
      probe (fun p : (Σ i, Fin (m i)) => node p.1) := by
  rw [substitution]
  unfold probe
  congr 1
  funext j
  unfold coordinates moment
  rw [Fintype.sum_sigma]
  simp [mul_comm]

theorem extend (p q : Power.Ring)
    (h : ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), probe w p = probe w q) (n : ℕ) :
    interpolate n p = interpolate n q := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℚ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro w hw
  have hm (i : Fin n) : ∃ m : ℕ, (m : ℚ) = w i := hw i (Set.mem_univ i)
  choose m hm using hm
  rw [← funext hm]
  change ((eval _).comp (interpolate n)) p = ((eval _).comp (interpolate n)) q
  rw [repeated]
  exact h _ _

open Matrix in
theorem solve (n : ℕ) (x : ℕ → ℚ) :
    ∃ w : Fin n → ℚ, ∀ i : ℕ, i<n → coordinates w i = x i := by
  let M := (vandermonde (node (n:=n)))ᵀ
  have hu : IsUnit M.det := by
    unfold M
    rw [det_transpose,isUnit_iff_ne_zero,det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (Nat.cast_injective (add_right_cancel hij : (i.val:ℚ)=j.val))
  let v : Fin n → ℚ := fun i => sign i.val * x i.val
  let w := M⁻¹ *ᵥ v
  have he : M *ᵥ w = v := by
    rw [show w=M⁻¹ *ᵥ v from rfl, mulVec_mulVec,mul_nonsing_inv M hu, one_mulVec]
  refine ⟨w,fun i hi => ?_⟩
  have e := congrFun he (⟨i,hi⟩ : Fin n)
  have eq : ∑ j, node j ^ i * w j = sign i * x i := by
    simpa only [M,v,mulVec,dotProduct,transpose_apply,vandermonde_apply] using e
  have sq : sign i * sign i = 1 := by
    unfold sign
    rw [←mul_pow,neg_one_mul,neg_neg,one_pow]
  rw [coordinates,eq,←mul_assoc,sq,one_mul]

theorem separates (p q : Power.Ring)
    (h : ∀ (ι : Type) [Fintype ι] (w : ι → ℚ), probe w p = probe w q) : p=q := by
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply MvPolynomial.funext
  intro x
  let n := (p.vars ∪ q.vars).sup id + 1
  obtain ⟨w,hw⟩ := solve n x
  have agree (r : Power.Ring) (inc : r.vars ⊆ p.vars ∪ q.vars) :
      eval x (MvPolynomial.map (Int.castRingHom ℚ) r) = eval w (interpolate n r) := by
    rw [eval_map]
    change (eval₂Hom _ x) r = ((eval w).comp (interpolate n)) r
    rw [substitution]
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    exact (hw i (Nat.lt_succ_of_le (Finset.le_sup (f:=id) (inc hi)))).symm
  rw [agree p Finset.subset_union_left,agree q Finset.subset_union_right,extend p q h]

end D7.Palette
