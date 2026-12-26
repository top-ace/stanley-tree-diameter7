import D7.Quadratic

/-!
# Algebra of the unknown positive head

These are the two obstructions after pairing the rows by size in
the single-head calculation. Only nonvanishing of the sizes is needed.
For two rows the two head intervals may overlap in one coordinate.
-/

noncomputable section
open Polynomial
namespace D7.Head
open D7.Low

variable {n : ℕ} (k m t : Fin n → ℚ)

def factor (r : Poly) (i : Fin n) : Poly := 1 + C (k i) * r + C (m i) * X

def perturbation : Prop :=
  ∀ r : Poly, (∏ i, factor k m r i) - (∏ i, factor k t r i) = X

def zeroLine (i : Fin n) : Poly := -C (k i)⁻¹ * (1 + C (m i)*X)

lemma restricted (hk : ∀ i, k i ≠ 0) (i : Fin n) :
    factor k t (zeroLine k m i) i = C (t i - m i)*X := by
  have e : C (k i) * C (k i)⁻¹ = (1:Poly) := by
    rw [←map_mul,mul_inv_cancel₀ (hk i),map_one]
  unfold factor zeroLine
  rw [map_sub]
  linear_combination -(1+C (m i)*X)*e

lemma restrict_product (hk : ∀ i, k i ≠ 0) (h : perturbation k m t) (i : Fin n) :
    C (t i - m i) *
      (∏ j ∈ (Finset.univ.erase i), factor k t (zeroLine k m i) j) = -1 := by
  have hi : factor k m (zeroLine k m i) i = 0 := by
    rw [restricted k m m hk,sub_self,map_zero,zero_mul]
  have eq := h (zeroLine k m i)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,zero_sub,
      ←Finset.mul_prod_erase _ _ (Finset.mem_univ i),restricted k m t hk] at eq
  apply mul_left_cancel₀ (X_ne_zero : (X:Poly) ≠ 0)
  linear_combination -eq

lemma slopes (hk : ∀ i, k i ≠ 0) (h : perturbation k m t) :
    (∀ i, t i / k i ≠ m i / k i) ∧
    (∀ i j, i≠j → t j / k j = m i / k i) := by
  constructor
  · intro i eq
    have e := restrict_product k m t hk h i
    have he : t i=m i := mul_right_cancel₀ (hk i) ((div_eq_div_iff (hk i) (hk i)).mp eq)
    rw [he,sub_self,map_zero,zero_mul] at e
    exact neg_ne_zero.mpr one_ne_zero e.symm
  · intro i j ne
    have hu : IsUnit (factor k t (zeroLine k m i) j) := by
      apply isUnit_of_dvd_one
      have hd := Finset.dvd_prod_of_mem (factor k t (zeroLine k m i))
        (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩)
      have hv := dvd_mul_of_dvd_right hd (C (t i-m i))
      rw [restrict_product k m t hk h i] at hv
      simpa using hv
    have hf := coeff_eq_zero_of_natDegree_lt
      (show (factor k t (zeroLine k m i) j).natDegree < 1 by
        rw [natDegree_eq_zero_of_isUnit hu]; decide)
    have hl : t j - k j * (k i)⁻¹ * m i = 0 := by
      simp [factor,zeroLine,coeff_one] at hf
      linear_combination hf
    apply (div_eq_div_iff (hk j) (hk i)).mpr
    have e := inv_mul_cancel₀ (hk i)
    linear_combination k i * hl + k j * m i * e

theorem three_or_more (hn : 3≤n) (hk : ∀ i, k i ≠ 0) :
    ¬ perturbation k m t := by
  intro h
  obtain ⟨ne,eq⟩ := slopes k m t hk h
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  exact ne a ((eq b a (by simp [a,b])).trans
    ((eq b c (by simp [b,c])).symm.trans (eq a c (by simp [a,c]))))

/-- Coefficients of u, the constant term and its linearization at the
uniform point, after the two terminal rows have been paired by size. -/
def twoEquations (u v r R s S : ℚ) : Prop :=
  ∃ d e a b : ℚ, d+e = -r+R+s-S ∧ v*d+u*e=0 ∧
    d*b+e*a+(d+r-s)*(e+r-s) = (r-s)*(R-s)

theorem two_rows {u v : ℚ} (hu : u≠0) {i j : ℕ} (h : i<j)
    (eq : ∀ x : ℕ → ℚ, twoEquations u v (x i) (x (i+1)) (x j) (x (j+1))) : False := by
  have ne : u≠v := by
    rintro rfl
    obtain ⟨d,e,a,b,hs,hw,_⟩ := eq (fun k => if k=j+1 then 1 else 0)
    simp only [ite_eq_right (by omega : i≠j+1),ite_eq_right (by omega : i+1≠j+1),
      ite_eq_right (by omega : j≠j+1),ite_true] at hs
    apply hu
    linear_combination u*hs-hw
  obtain ⟨d,e,a,b,hs,hw,hc⟩ :=
    eq (fun k => if k=i then 1 else if k=j+1 then -1 else 0)
  simp only [ite_true,ite_eq_right (by omega : i+1≠i),ite_eq_right (by omega : j≠i),
    ite_eq_right (by omega : j+1≠i),ite_eq_right (by omega : i+1≠j+1),
    ite_eq_right (by omega : j≠j+1)] at hs hc
  have d0 : d=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination u*hs-hw
  have e0 : e=0 := by linarith
  rw [d0,e0] at hc
  norm_num at hc

end D7.Head
