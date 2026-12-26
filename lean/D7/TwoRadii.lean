import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The two-radii obstruction

Given two nonzero complex shifts of different moduli on the circle
through zero, a product with positive real sizes cannot take its value
at zero at both shifts unless all sizes equal the circle radius.
-/

noncomputable section
namespace D7.Radii

lemma strict_log {a u v : ℝ} (hu : 0<u) (huv : u<v) (hv : 0 < 1+a*v) (ha : a≠0) :
    u/v * Real.log (1+a*v) < Real.log (1+a*u) := by
  have pos : 0<v := hu.trans huv
  have ne : (1:ℝ) ≠ 1+a*v := by
    exact fun h => mul_ne_zero ha pos.ne' (by linarith)
  have h' := strictConcaveOn_log_Ioi.2 (show (1:ℝ) ∈ Set.Ioi 0 from (show (0:ℝ)<1 by norm_num))
    (show 1+a*v ∈ Set.Ioi 0 from hv) ne
    (show 0 < 1-u/v by rw [sub_pos,div_lt_one pos]; exact huv)
    (div_pos hu pos) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Real.log_one,
      mul_zero,zero_add] at h'
  rwa [show (1-u/v)*1 + u/v*(1+a*v) = 1+a*u by field_simp; ring] at h'

theorem two_values {I : Type} [Fintype I] {a : I → ℝ} {u v : ℝ}
    (hu : 0<u) (huv : u<v)
    (posU : ∀ i, 0 < 1+a i*u) (posV : ∀ i, 0 < 1+a i*v)
    (hU : ∏ i, (1+a i*u) = 1) (hV : ∏ i, (1+a i*v) = 1) :
    ∀ i, a i=0 := by
  intro i
  by_contra hi
  have hle (j : I) (_ : j ∈ Finset.univ) :
      u/v * Real.log (1+a j*v) ≤ Real.log (1+a j*u) := by
    by_cases h : a j=0
    · simp [h]
    exact (strict_log hu huv (posV j) h).le
  have h := Finset.sum_lt_sum hle ⟨i,Finset.mem_univ i, strict_log hu huv (posV i) hi⟩
  rw [←Finset.mul_sum, ←Real.log_prod (fun j _ => (posV j).ne'),
    ←Real.log_prod (fun j _ => (posU j).ne'),hU,hV,Real.log_one,mul_zero] at h
  exact lt_irrefl _ h

open Complex

def slope (p t : ℝ) := (p-t)/(p*t^2)

lemma ratio {p t : ℝ} {w : ℂ} (hp : 0<p) (ht : 0<t)
    (hw : normSq (w + p) = p^2) :
    1+slope p t*normSq w = normSq (w + t) / t^2 := by
  simp only [normSq_apply,add_re,add_im,ofReal_re,ofReal_im,add_zero] at hw ⊢
  unfold slope
  field_simp
  linear_combination -t * hw

lemma root_product {I : Type} [Fintype I] {p : ℝ} (t : I → ℝ) {w : ℂ}
    (hp : 0<p) (ht : ∀ i, 0<t i) (hw : normSq (w + p) = p^2)
    (eq : ∏ i, (w + (t i:ℂ)) = ∏ i, (t i:ℂ)) :
    (∀ i, 0 < 1+slope p (t i)*normSq w) ∧
    ∏ i, (1+slope p (t i)*normSq w) = 1 := by
  have hn : ∏ i, (t i:ℂ) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => ofReal_ne_zero.mpr (ht i).ne')
  constructor
  · intro i
    have nz := Finset.prod_ne_zero_iff.mp (eq ▸ hn : ∏ i, (w+(t i:ℂ)) ≠ 0)
      i (Finset.mem_univ _)
    rw [ratio hp (ht i) hw]
    exact div_pos (normSq_pos.mpr nz) (pow_pos (ht i) 2)
  · simp_rw [fun i => ratio hp (ht i) hw]
    rw [Finset.prod_div_distrib,←map_prod,eq,map_prod]
    simp only [normSq_ofReal,←pow_two]
    exact div_self (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i).ne'))

theorem uniform {I : Type} [Fintype I] {p : ℝ} (t : I → ℝ) {w z : ℂ}
    (hp : 0<p) (ht : ∀ i, 0<t i) (hw : normSq (w + p) = p^2)
    (hz : normSq (z + p) = p^2) (wn : w≠0) (zn : z≠0)
    (different : normSq w ≠ normSq z)
    (ew : ∏ i, (w + (t i:ℂ)) = ∏ i, (t i:ℂ))
    (ez : ∏ i, (z + (t i:ℂ)) = ∏ i, (t i:ℂ)) : ∀ i, t i=p := by
  obtain ⟨pw,w0⟩ := root_product t hp ht hw ew
  obtain ⟨pz,z0⟩ := root_product t hp ht hz ez
  have zero : ∀ i, slope p (t i)=0 := by
    rcases different.lt_or_gt with l|l
    · exact two_values (a:=fun i => slope p (t i)) (normSq_pos.mpr wn) l pw pz w0 z0
    · exact two_values (a:=fun i => slope p (t i)) (normSq_pos.mpr zn) l pz pw z0 w0
  intro i
  have e := zero i
  unfold slope at e
  have h := ht i
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right (by positivity))).symm

end D7.Radii
