import D7.StateBinomial

/-!
# Separating positive rows by a prime factor

At a=-1 the factor with first coordinate d is a nonzero scalar
times 1-y^d. Choose a prime passing through a primitive d-th root.
A matched factor at the current maximal degree must have the same
degree. Eliminating y then forces equality of the two monic terminal
polynomials, without introducing fractional powers.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

lemma point_prime {r : Bi} (ζ : Closure) (hr : r ≠ 0) (h : specialPoint ζ r = 0) :
    ∃ f : Bi, Prime f ∧ f ∣ r ∧ specialPoint ζ f = 0 := by
  induction r using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hr rfl).elim
  | h₂ a ha => exact ((ha.map (specialPoint ζ)).ne_zero h).elim
  | h₃ a f ha hf ih =>
    rw [_root_.map_mul,mul_eq_zero] at h
    rcases h with hx|hx
    · exact ⟨f,hf,dvd_mul_right _ _,hx⟩
    obtain ⟨g,hg,hd,he⟩ := ih ha hx
    exact ⟨g,hg,hd.trans (dvd_mul_left _ _),he⟩

lemma point_divisor {p : Tag} (hp : 0 < p.1) {f : Bi} {ζ : Closure}
    (he : specialPoint ζ f = 0) (hd : f ∣ binomial p) : 0 < f.natDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  have hh := eq_C_of_natDegree_eq_zero h
  rw [hh,point_const,map_eq_zero_iff _ (algebraMap ℚ Closure).injective] at he
  have e : atPair (-1) 0 f = 0 := by
    rw [hh]
    exact (eval₂_C _ _).trans he
  obtain ⟨a,ha⟩ := hd
  have eq := congrArg (atPair (-1) 0) ha
  rw [binomial_eval,_root_.map_mul,e,zero_mul,packetValue,zero_pow hp.ne',
    zero_mul,sub_zero] at eq
  exact negative_sample p.2 eq

lemma monic_terminals (c : Row) : (terminalPolynomial c).Monic :=
  monic_multisetProd_X_sub_C _

lemma terminal_injective : Function.Injective terminalPolynomial := by
  intro c d h
  have e := congrArg Polynomial.roots h
  rw [terminalPolynomial,terminalPolynomial,roots_multiset_prod_X_sub_C,
    roots_multiset_prod_X_sub_C] at e
  exact Multiset.map_injective Nat.cast_injective e

lemma proportional {c d : Row}
    (h : C (residue (-1) d)*terminalPolynomial c =
         C (residue (-1) c)*terminalPolynomial d) : c=d := by
  have e := congrArg Polynomial.leadingCoeff h
  simp only [leadingCoeff_mul,leadingCoeff_C,(monic_terminals _).leadingCoeff,mul_one] at e
  rw [e] at h
  exact terminal_injective (mul_left_cancel₀ (C_ne_zero.mpr (negative_sample _)) h)

lemma binomial_match {p q : Tag} (hp : 0 < p.1) (hq : 0 < q.1) (hle : q.1 ≤ p.1)
    {ζ : Closure} (hζ : IsPrimitiveRoot ζ p.1) {f : Bi} (he : specialPoint ζ f = 0)
    (ha : f ∣ binomial p) (hb : f ∣ binomial q) : p = q := by
  have hh : specialPoint ζ (binomial q) = 0 := by
    obtain ⟨a,e⟩ := hb
    rw [e,_root_.map_mul,he,zero_mul]
  have eq : p.1 = q.1 := (hle.eq_or_lt.resolve_right fun hlt =>
    hζ.pow_ne_one_of_pos_of_lt hq.ne' hlt ((binomial_root q ζ).mp hh)).symm
  refine Prod.ext eq (proportional ?_)
  have hd : f ∣ C (C (residue (-1) q.2)*terminalPolynomial p.2 -
      C (residue (-1) p.2)*terminalPolynomial q.2) := by
    have e := dvd_sub (dvd_mul_of_dvd_right ha (C (C (residue (-1) q.2))))
      (dvd_mul_of_dvd_right hb (C (C (residue (-1) p.2))))
    refine e.trans (dvd_of_eq ?_)
    rw [binomial,binomial,eq,_root_.map_sub,_root_.map_mul,_root_.map_mul]
    ring
  by_contra hn
  have bound := natDegree_le_of_dvd hd (C_ne_zero.mpr (sub_ne_zero.mpr hn))
  rw [natDegree_C] at bound
  exact (point_divisor hp he ha).not_ge bound

end D7.State

