import D7.LawSeed

/-! # A common surviving term for the recursively defined seed -/
noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.Arc
open Initial SeriesOps

lemma value_sum (j h : ℕ) :
    startValue j (1+y h)=∑ r ∈ Finset.range (j+2), C ((seed j).coeff r)*y h^r := by
  let ev : Polynomial ℚ →+* PS := Polynomial.eval₂RingHom C (y h)
  have k : ev (seed j)=startValue j (1+y h) := by
    rw [seed,startValue,map_iterate,map_add,map_one,
      show ev Polynomial.X=y h from Polynomial.eval₂_X _ _]
    simp only [Function.comp_def,map_one,startValue]
  rw [←k]
  exact Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (seed_peak j).1) _

variable {j : ℕ} (a : Input j)

def principal : PS :=
  ∑ p ∈ a.terms, C (a.coef p) * mon p.2 * startValue j (1+y p.1)

lemma main_sum (m : Mon) : MvPowerSeries.coeff m (principal a)=
    ∑ p ∈ a.terms, ∑ r ∈ Finset.range (j+2),
      if bump p r=m then a.coef p*(seed j).coeff r else 0 := by
  rw [principal,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [value_sum,Finset.mul_sum,map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have mm : mon p.2*y p.1^r=mon (bump p r) := by
    rw [mon,y,X_pow_eq,monomial_mul_monomial,one_mul]
    rfl
  rw [mul_mul_mul_comm,mm,←map_mul,coeff_C_mul,mon,coeff_monomial]
  by_cases e : bump p r=m
  · simp [e]
  simp [e,Ne.symm e]

lemma main_support {m : Mon} (h : MvPowerSeries.coeff m (principal a)≠0) :
    m∈candidates a := by
  rw [main_sum] at h
  obtain ⟨p,hp,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r,hr,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have e : bump p r=m := by_contra fun ne => nz (ite_eq_right ne)
  exact Finset.mem_image.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,e⟩

lemma main_witness {p : Entry} (hp : Preferred a p) :
    MvPowerSeries.coeff (bump p (j+1)) (principal a)≠0 := by
  rw [main_sum,Finset.sum_eq_single_of_mem p hp.1]
  · rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl,(seed_peak j).2]
      exact mul_ne_zero (a.present p hp.1) (amp_ne _)
    intro r hr ne
    rw [Finset.mem_range] at hr
    exact ite_eq_right (fun hit => ne (unique_top a hp hp.1 (by omega) hit).2)
  intro q hq ne
  refine Finset.sum_eq_zero (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  exact ite_eq_right (fun hit => ne (unique_top a hp hq (by omega) hit).1)

end D7.Arc
