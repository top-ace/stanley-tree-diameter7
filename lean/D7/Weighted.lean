import D7.SeriesOps
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# A finite sum with translation-invariant multipliers

This proves the noncancellation after different shifts are combined.
All the products and the final sum are operations on formal series.
The inputs are actual homogeneous polynomials at the ratios of units.
-/

noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

lemma least_sum {I : Type} {s : Finset I} (hs : s.Nonempty)
    (m : I → Mon) (c : I → ℚ) (F : I → PS)
    (hi : ∀ i ∈ s, InitialTerm (F i) (m i) (c i))
    (hd : Set.InjOn m (s:Set I)) :
    ∃ i ∈ s, InitialTerm (∑ j ∈ s, F j : PS) (m i) (c i) := by
  obtain ⟨i,mem,least⟩ := s.exists_min_image (fun i => toLex (m i)) hs
  refine ⟨i,mem,?_,(hi i mem).2.1,?_⟩
  · change MvPowerSeries.coeff (m i) (∑ j ∈ s, F j) = _
    rw [map_sum,Finset.sum_eq_single_of_mem i mem,at_coeff (hi i mem)]
    intro j hj ne
    exact before (hi j hj)
      (lt_of_le_of_ne (least j hj) (fun e => ne (hd mem hj (toLex_inj.mp e)).symm))
  intro r hr
  change MvPowerSeries.coeff r (∑ j ∈ s, F j) = _
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j hj => before (hi j hj) (hr.trans_le (least j hj)))

def evalAt (p : MP) (z : ℕᵒᵈ → PS) := MvPolynomial.eval₂ C z p

def Invariant (p : MP) : Prop :=
  ∀ (z : ℕᵒᵈ → PS) (u : PS), evalAt p (fun i => z i + u) = evalAt p z

def weight : Mon →+ ℕ := Finsupp.weight (1 : ℕᵒᵈ → ℕ)

theorem homogeneous {p : MP} {r : ℕ} (hn : p≠0) (hi : Invariant p)
    (hh : p.IsHomogeneous r) :
    ∃ m c, InitialTerm (evalAt p ratio) m c ∧ weight m = r := by
  have e := hi ratio (-1)
  simp only [←sub_eq_add_neg] at e
  rw [←e,evalAt,MvPolynomial.eval₂_eq]
  let F : Mon → PS := fun n => C (p.coeff n)*∏ i ∈ n.support, (ratio i-1)^n i
  have hs (n : Mon) (h : n ∈ p.support) : InitialTerm (F n) n (p.coeff n) := by
    have hc : InitialTerm (C (p.coeff n) : PS) 0 (p.coeff n) :=
      constant (by simp) (MvPolynomial.mem_support_iff.mp h)
    simpa [F] using times hc (start_monomial n)
  obtain ⟨n,mem,h⟩ := least_sum (MvPolynomial.support_nonempty.mpr hn) id
    (fun n => p.coeff n) F hs (fun _ _ _ _ eq => eq)
  exact ⟨n,p.coeff n,h,hh (MvPolynomial.mem_support_iff.mp mem)⟩

def bracket (R : ℕ → PS) (t : ℚ) (d : ℕ) : PS :=
  R d - C t * (Y d * (1 + y 1)) * R 1

lemma bracket_initial {R : ℕ → PS} {t : ℚ} {m : Mon} {c : ℚ} {d : ℕ} (ht : t ≠ 1)
    (ha : InitialTerm (R d) m c) (hb : InitialTerm (R 1) m c) :
    InitialTerm (bracket R t d) m ((1-t)*c) := by
  by_cases h0 : t=0
  · simpa [bracket,h0] using ha
  have hu : InitialTerm (C t*(Y d*(1+y 1)) : PS) 0 t :=
    constant (by simp [Y,y]) h0
  have hv : InitialTerm (C t * (Y d * (1 + y 1)) * R 1 : PS) m (t*c) := by
    simpa using times hu hb
  refine ⟨?_,mul_ne_zero (sub_ne_zero.mpr ht.symm) ha.2.1,?_⟩
  · change MvPowerSeries.coeff m (bracket R t d) = _
    rw [bracket,map_sub,at_coeff ha,at_coeff hv,sub_mul,one_mul]
  intro n hn
  change MvPowerSeries.coeff n (bracket R t d) = _
  rw [bracket,map_sub,before ha hn,before hv hn,sub_zero]

theorem combine {R : ℕ → PS} {t : ℚ} {m : Mon} {c : ℚ}
    (ht : t ≠ 1) (hr : ∀ d, 0<d → InitialTerm (R d) m c)
    {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0<d)
    (p : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hp : ∀ d ∈ s, p d ≠ 0 ∧ Invariant (p d) ∧ (p d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (p d) ratio * bracket R t d ≠ 0 := by
  have init (d : ℕ) (h : d ∈ s) :
      ∃ u e, InitialTerm (evalAt (p d) ratio) u e ∧ weight u = r d := by
    obtain ⟨ne,inv,hom⟩ := hp d h
    exact homogeneous ne inv hom
  choose! u e h using init
  let n (d : ℕ) := u d + m
  let f (d : ℕ) := e d * ((1-t)*c)
  let F (d : ℕ) := evalAt (p d) ratio * bracket R t d
  have ht' (d : ℕ) (mem : d ∈ s) : InitialTerm (F d) (n d) (f d) :=
    times (h d mem).1 (bracket_initial ht (hr d (hpos d mem)) (hr 1 (by decide)))
  have hinj : Set.InjOn n (s:Set ℕ) := by
    intro i hi j hj eq
    have same : u i = u j := add_right_cancel eq
    exact hd hi hj ((h i hi).2.symm.trans ((congrArg weight same).trans (h j hj).2))
  obtain ⟨i,_,first⟩ := least_sum hs n f F ht' hinj
  intro hz
  have e0 := at_coeff first
  change ∑ d ∈ s, F d = 0 at hz
  rw [hz,map_zero] at e0
  exact first.2.1 e0.symm

/-- The shift set need not be an interval, and no upper bound is imposed
on its largest element. Its members are the nonzero multiplier indices. -/
theorem marked_sum {j : ℕ} (a : Input j) (R : ℕ → PS)
    (expansion : ∀ d, 0<d → ∀ m, R d m ≠ base a m →
      ∃ p ∈ a.terms, ∃ b : Blocks p, corrected b d = m)
    {t : ℚ} (ht : t≠1) {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0<d)
    (p : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hp : ∀ d ∈ s, p d ≠ 0 ∧ Invariant (p d) ∧ (p d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (p d) ratio * bracket R t d ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := all_shifts a R expansion
  exact combine ht h hs hpos p r hd hp

end D7.SeriesOps
