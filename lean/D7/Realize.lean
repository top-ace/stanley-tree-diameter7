import D7.Falling

/-!
# Realizing the constant numerators and the derivative in formal series

The Stirling sum is evaluated at 1 + y_h.  The left side of the last
identity uses the original coefficient table at each root, and its
right side uses the translated polynomial with like terms collected.
-/

noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

def realize : MP →+* PS := MvPolynomial.eval₂Hom C X

def bs (m : Mon) : PS := ∏ i ∈ m.support, (1+X i)^m i

lemma realize_monomial (n : Mon) (c : ℚ) :
    realize (MvPolynomial.monomial n c) = C c * mon n := by
  rw [realize,MvPolynomial.eval₂Hom_monomial]
  have e : ∏ i ∈ n.support, (X i : PS)^n i = mon n := by
    have h := mon_sum n.support (fun i => Finsupp.single i (n i))
    have h' : ∑ i ∈ n.support, Finsupp.single i (n i) = n := Finsupp.sum_single n
    rw [h'] at h
    rw [h]
    exact Finset.prod_congr rfl (fun i _ => X_pow_eq _ _)
  exact congrArg (C c * ·) e

lemma realize_shift (n : Mon) (c : ℚ) :
    realize (shift (MvPolynomial.monomial n c)) = C c * bs n := by
  rw [shift,MvPolynomial.bind₁_monomial,map_mul,map_prod]
  simp only [map_pow,map_add,map_one,realize,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X',bs]

lemma shifted_sum (P : MP) :
    (∑ n ∈ P.support, C (P.coeff n) * bs n) =
      ∑ m ∈ (shift P).support, C ((shift P).coeff m) * mon m := by
  have e := congrArg (fun p => realize (shift p)) (MvPolynomial.as_sum P)
  have f := congrArg realize (MvPolynomial.as_sum (shift P))
  simp only [map_sum,realize_shift] at e
  simp only [map_sum,realize_monomial] at f
  exact e.symm.trans f

theorem derivative_sum (P : MP) (g : Mon) :
    (∑ n ∈ P.support, C (P.coeff n * falling n g) * bs n) =
      bs g * ∑ m ∈ (shift P).support,
        C ((shift P).coeff m * falling m g) * mon (m-g) := by
  have h := congrArg realize (collect_derivative P g)
  simp only [weighted,differentiated,map_mul,map_sum,realize_shift,
    realize_monomial,map_one,one_mul] at h
  simpa only [map_mul] using h

def cumulant (j h : ℕ) : PS :=
  ∑ q ∈ Finset.range (j+2), C ((Nat.stirlingSecond (j+1) q : ℚ)*mu q) * (1+y h)^q

lemma full_binomial (x : PS) (q j : ℕ) (hq : q < j+2) :
    (1+x)^q = ∑ r ∈ Finset.range (j+2), C (q.choose r : ℚ) * x^r := by
  rw [add_comm,add_pow]
  calc
    _ = ∑ r ∈ Finset.range (q+1), C (q.choose r : ℚ) * x^r := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hq)
      intro r _ hn
      rw [Finset.mem_range] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega : q<r),Nat.cast_zero,map_zero,zero_mul]

lemma cumulant_sum (j h : ℕ) :
    cumulant j h = ∑ r ∈ Finset.range (j+2), C (Initial.coeff j r) * y h^r := by
  unfold cumulant
  have e (q : ℕ) (hq : q ∈ Finset.range (j+2)) :
      C ((Nat.stirlingSecond (j+1) q : ℚ)*mu q) * (1+y h)^q =
      ∑ r ∈ Finset.range (j+2),
        C ((Nat.stirlingSecond (j+1) q : ℚ)*mu q*q.choose r) * y h^r := by
    rw [full_binomial _ _ _ (Finset.mem_range.mp hq),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => by rw [map_mul _ (_ * _) _,mul_assoc])
  rw [Finset.sum_congr rfl e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Initial.coeff,map_sum,Finset.sum_mul]

theorem basic_formula {j : ℕ} (a : Input j) :
    basic a = ∑ p ∈ a.terms, C (a.coef p) * mon p.2 * cumulant j p.1 := by
  ext v
  change base a v = _
  rw [base,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [cumulant_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  have eq : C (a.coef p)*mon p.2*(C (Initial.coeff j r)*y p.1^r) =
      C (a.coef p * Initial.coeff j r) * mon (bump p r) := by
    have mm : mon p.2 * y p.1^r = mon (bump p r) := by
      rw [mon,y,X_pow_eq,monomial_mul_monomial,one_mul]
      rfl
    rw [map_mul,←mm]
    ring
  rw [eq,coeff_C_mul,mon,coeff_monomial]
  by_cases e : bump p r = v
  · simp [e]
  · simp [e,Ne.symm e]

variable {j : ℕ} (T : Table j)

lemma collect_sum (f : Entry → PS) :
    (∑ p ∈ (collect T).terms, f p) =
    ∑ h ∈ T.roots, ∑ m ∈ (shift (T.poly h)).support, f (h,m) := by
  change (∑ p ∈ terms T, f p) = _
  rw [terms,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro h _
    exact Finset.sum_image (fun _ _ _ _ e => congrArg Prod.snd e)
  intro h _ k _ hne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨n,_,e⟩ := Finset.mem_image.mp hv'
  exact hne (congrArg Prod.fst e).symm

theorem unmarked_table :
    basic (collect T) =
      ∑ h ∈ T.roots, (∑ n ∈ (T.poly h).support, C ((T.poly h).coeff n) * bs n) *
        cumulant j h := by
  rw [basic_formula,collect_sum]
  exact Finset.sum_congr rfl (fun h _ => by rw [shifted_sum,Finset.sum_mul]; rfl)

end D7.SeriesOps
