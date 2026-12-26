import D7.Grouped
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# From the multiset coefficient table to the translated input

A monomial at h is the ordinary-label multiset of the corresponding
row. The change of variables is invertible even if different translated
terms cancel. The collected coefficients satisfy the bounds needed for
the initial term of the grouped marked formula.
-/

noncomputable section
open scoped Classical
open OrderDual MvPolynomial
namespace D7.SeriesOps
open Initial

def shift : MP →ₐ[ℚ] MP := bind₁ (fun i => 1+X i)

lemma unshift (P : MP) : bind₁ (fun i => X i-1) (shift P) = P := by
  have e : (bind₁ (fun i => X i-1) : MP →ₐ[ℚ] MP).comp shift = AlgHom.id ℚ MP := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift,bind₁_X_right]
  exact DFunLike.congr_fun e P

lemma survives {P : MP} (h : P≠0) : shift P ≠ 0 := by
  intro hz
  have e := unshift P
  rw [hz,map_zero] at e
  exact h e.symm

lemma bound_degree (P : MP) : (shift P).totalDegree ≤ P.totalDegree := by
  have e := congrArg shift (MvPolynomial.as_sum P)
  rw [e,map_sum]
  apply totalDegree_finsetSum_le
  intro n hn
  rw [shift,bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hn)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hx : totalDegree (1+X i : MP) ≤ 1 := by
    apply (totalDegree_add _ _).trans
    rw [totalDegree_one,totalDegree_X]
    decide
  simpa using Nat.mul_le_mul_left (n i) hx

structure Table (j : ℕ) where
  roots : Finset ℕ
  poly : ℕ → MP
  pos : ∀ h ∈ roots, 0 < h
  nonzero : ∃ h ∈ roots, poly h ≠ 0
  length : ∀ h ∈ roots, (poly h).IsHomogeneous j

variable {j : ℕ} (T : Table j)

def terms := T.roots.biUnion fun h => (shift (T.poly h)).support.image (fun n => (h,n))

lemma has_terms : (terms T).Nonempty := by
  obtain ⟨h,mem,ne⟩ := T.nonzero
  obtain ⟨n,hm⟩ := MvPolynomial.support_nonempty.mpr (survives ne)
  exact ⟨(h,n),Finset.mem_biUnion.mpr ⟨h,mem,Finset.mem_image.mpr ⟨n,hm,rfl⟩⟩⟩

lemma term_mem (p : Entry) (h : p ∈ terms T) :
    p.1 ∈ T.roots ∧ p.2 ∈ (shift (T.poly p.1)).support := by
  obtain ⟨a,ha,h'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h'
  exact ⟨ha,hn⟩

def collect : Input j where
  terms := terms T
  exists_term := has_terms T
  coef := fun p => (shift (T.poly p.1)).coeff p.2
  present := fun p h => MvPolynomial.mem_support_iff.mp (term_mem T p h).2
  bounded := by
    intro p h i
    obtain ⟨h0,h1⟩ := term_mem T p h
    have nz : T.poly p.1 ≠ 0 := by
      intro he
      rw [he,map_zero] at h1
      simp at h1
    exact (le_degreeOf_of_mem_support (toDual i) h1).trans
      ((degreeOf_le_totalDegree _ _).trans ((bound_degree _).trans
        ((T.length _ h0).totalDegree nz).le))

variable (S : (p : Entry) → Finset (Pattern p))

theorem from_table :
    ∃ m c, InitialTerm (base (collect T)) m c ∧
      ∀ d, 0<d → InitialTerm (transform (collect T) S d) m c :=
  grouped (collect T) S

theorem combined_table {t : ℚ} (ht : t≠1) {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ d ∈ s, 0<d) (f : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hf : ∀ d ∈ s, f d ≠ 0 ∧ Invariant (f d) ∧ (f d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (f d) ratio * bracket (transform (collect T) S) t d ≠ 0 :=
  grouped_sum (collect T) S ht hs hpos f r hd hf

end D7.SeriesOps
