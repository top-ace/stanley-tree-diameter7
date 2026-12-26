import D7.RowRecPair
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A prime factor at a primitive direction

Write the difference of a univariate polynomial as P(ZT)-P(T),
viewed as a polynomial in T over ℚ[Z]. Its leading coefficient
is lc(P)(Z^d-1). A prime factor whose leading coefficient vanishes
at a primitive d-th root cannot divide any such nonzero difference
of smaller degree. This replaces the formal-root argument by
factorization in ℚ[Z][T].
-/

noncomputable section
namespace D7.State
open Polynomial

abbrev Uni := Polynomial ℚ
abbrev Bi := Polynomial Uni
abbrev Closure := AlgebraicClosure ℚ

def delta (p : Uni) : Bi := (p.map C).comp (C X * X) - p.map C
def direction (ζ : Closure) : Uni →+* Closure := eval₂RingHom (algebraMap ℚ _) ζ

lemma delta_sub (p q : Uni) : delta (p-q) = delta p - delta q := by
  unfold delta
  rw [Polynomial.map_sub,sub_comp]
  ring

lemma delta_ignore (p : Uni) (c : ℚ) : delta (p-C c) = delta p := by
  rw [delta_sub]
  simp [delta]

lemma delta_top {p : Uni} (hp : 0 < p.natDegree) :
    (delta p).leadingCoeff = C p.leadingCoeff * (X ^ p.natDegree - 1) := by
  have h : ((p.map C).comp (C X*X) : Bi).natDegree = p.natDegree := by
    rw [natDegree_comp,natDegree_C_mul_X _ X_ne_zero,natDegree_map,mul_one]
  have h₁ := ne_zero_of_natDegree_gt (hp.trans_eq h.symm)
  have h₂ : (p.map C : Bi) ≠ 0 :=
    ne_zero_of_natDegree_gt (hp.trans_eq (natDegree_map _).symm)
  have hd : ((p.map C).comp (C X*X) : Bi).degree = (p.map C : Bi).degree := by
    rw [degree_eq_natDegree h₁,degree_eq_natDegree h₂,h,natDegree_map]
  have hn : (X^p.natDegree : Uni) ≠ 1 := by
    intro e
    have ev := congrArg (eval 0) e
    simp [hp.ne'] at ev
  have hc : (C p.leadingCoeff : Uni) ≠ 0 :=
    C_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have he : ((p.map C).comp (C X*X) : Bi).leadingCoeff =
      C p.leadingCoeff * X^p.natDegree := by
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ X_ne_zero]; exact one_ne_zero),
      leadingCoeff_map,leadingCoeff_C_mul_X,natDegree_map]
  have hx : ((p.map C).comp (C X*X) : Bi).leadingCoeff ≠ (p.map C : Bi).leadingCoeff := by
    rw [he,leadingCoeff_map]
    intro e
    exact hn (mul_left_cancel₀ hc (e.trans (mul_one _).symm))
  rw [delta,leadingCoeff_sub_of_degree_eq hd hx,he,leadingCoeff_map,mul_sub,mul_one]

lemma delta_nonzero {p : Uni} (hp : 0 < p.natDegree) : delta p ≠ 0 := by
  rw [←leadingCoeff_ne_zero,delta_top hp]
  refine mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))) ?_
  intro e
  have ev := congrArg (eval 0) e
  simp [hp.ne'] at ev

lemma direction_iff {p : Uni} (hp : 0 < p.natDegree) (ζ : Closure) :
    direction ζ (delta p).leadingCoeff = 0 ↔ ζ ^ p.natDegree = 1 := by
  have hc : algebraMap ℚ Closure p.leadingCoeff ≠ 0 :=
    (_root_.map_ne_zero (algebraMap ℚ Closure)).mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  have e : direction ζ X = ζ := eval₂_X _ _
  have c : direction ζ (C p.leadingCoeff) = algebraMap ℚ Closure p.leadingCoeff :=
    eval₂_C _ _
  rw [delta_top hp,map_mul,c,mul_eq_zero,or_iff_right hc,map_sub,map_pow,e,map_one,sub_eq_zero]

lemma prime_at {r : Bi} (ζ : Closure) (hr : r ≠ 0) (h : direction ζ r.leadingCoeff = 0) :
    ∃ f : Bi, Prime f ∧ f ∣ r ∧ direction ζ f.leadingCoeff = 0 := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hr rfl).elim
  | h₂ a ha =>
    obtain ⟨u,hu,rfl⟩ := Polynomial.isUnit_iff.mp ha
    rw [leadingCoeff_C] at h
    exact ((hu.map (direction ζ)).ne_zero h).elim
  | h₃ a f ha hf ih =>
    rw [leadingCoeff_mul,map_mul,mul_eq_zero] at h
    rcases h with hx|hx
    · exact ⟨f,hf,dvd_mul_right _ _,hx⟩
    obtain ⟨g,hg,hd,he⟩ := ih ha hx
    exact ⟨g,hg,hd.trans (dvd_mul_left _ _),he⟩

lemma direction_dvd {f r : Bi} {ζ : Closure} (hf : direction ζ f.leadingCoeff = 0)
    (hd : f ∣ r) : direction ζ r.leadingCoeff = 0 := by
  obtain ⟨a,rfl⟩ := hd
  rw [leadingCoeff_mul,map_mul,hf,zero_mul]

lemma prime_direction {p : Uni} (hp : 0 < p.natDegree) :
    ∃ (ζ : Closure) (f : Bi), IsPrimitiveRoot ζ p.natDegree ∧
      Prime f ∧ f ∣ delta p ∧ direction ζ f.leadingCoeff = 0 := by
  let : NeZero p.natDegree := ⟨hp.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Closure p.natDegree
  obtain ⟨f,hf,hd,he⟩ := prime_at ζ (delta_nonzero hp) ((direction_iff hp ζ).mpr hζ.pow_eq_one)
  exact ⟨ζ,f,hζ,hf,hd,he⟩

end D7.State

