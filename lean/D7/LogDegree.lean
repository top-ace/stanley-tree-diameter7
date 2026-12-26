import D7.Exceptional
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The leading ratios on the intersection of the two hyperplanes

For a row of maximal size one can eliminate the second logarithmic
derivative completely using W = P'Q - PQ'. At s = -t the rescaled
ratio has limit deg Q - deg W / 2. This is at least one.
-/

noncomputable section
open Polynomial Filter Asymptotics
open scoped Topology
namespace D7.Ratio
open Pole Low

def L (P : Poly) (s : ℚ) := eval s (derivative P) / eval s P
def half (P : Poly) (s : ℚ) := eval s (derivative (derivative P)) / (2*eval s P)
def large (P Q : Poly) (s : ℚ) := L (W P Q) s / 2 - L Q s
def short (P Q : Poly) (s : ℚ) := L P s - L Q s

lemma regular {P : Poly} (hp : P≠0) : ∀ᶠ t : ℚ in atTop, eval (-t) P ≠ 0 :=
  tendsto_neg_atTop_atBot.eventually (eventually_atBot_not_isRoot hp)

lemma leading {P : Poly} (hp : P≠0) :
    Tendsto (fun s => s * L P s) atBot (𝓝 (P.natDegree : ℚ)) := by
  by_cases hz : P.natDegree=0
  · simp [L,derivative_of_natDegree_zero hz,hz]
  have hn : derivative P ≠ 0 := derivative_ne_zero.mpr hz
  have hg : (X*derivative P).natDegree = P.natDegree := by
    rw [natDegree_X_mul hn,natDegree_derivative]
    omega
  have h := (isEquivalent_atBot_div (X * derivative P) P).symm
  have e : (X*derivative P).leadingCoeff / P.leadingCoeff = (P.natDegree:ℚ) := by
    rw [leadingCoeff_mul,leadingCoeff_X,leadingCoeff_derivative,one_mul,
      mul_comm, mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr hp)]
  simp only [e,hg,sub_self,zpow_zero,mul_one,eval_mul,eval_X] at h
  simp only [L,←mul_div_assoc]
  exact h.tendsto_nhds tendsto_const_nhds

lemma at_minus {P : Poly} (hp : P≠0) :
    Tendsto (fun t => t * L P (-t)) atTop (𝓝 (-(P.natDegree : ℚ))) := by
  simpa [Function.comp_def] using
    ((leading hp).comp (tendsto_neg_atTop_atBot (G:=ℚ))).neg

lemma eventually_equal {P Q : Poly}
    (h : ∀ᶠ t : ℚ in atTop, eval (-t) P = eval (-t) Q) : P=Q := by
  by_contra he
  obtain ⟨t,ht,hne⟩ := (h.and (regular (sub_ne_zero.mpr he))).exists
  exact hne (by rw [eval_sub,ht,sub_self])

lemma equal_degree {P Q : Poly} (hp : P≠0) (hq : Q≠0)
    (hz : W P Q=0) : P.natDegree=Q.natDegree := by
  have h : (fun t => t * L P (-t)) =ᶠ[atTop] (fun t => t * L Q (-t)) := by
    filter_upwards [regular hp,regular hq] with t a b
    have e := congrArg (eval (-t)) hz
    rw [W,eval_sub,eval_mul,eval_mul,eval_zero] at e
    exact congrArg (t * ·) ((div_eq_div_iff a b).mpr (by rw [mul_comm _ (eval (-t) P)]; exact sub_eq_zero.mp e))
  have e := tendsto_nhds_unique ((at_minus hp).congr' h) (at_minus hq)
  exact_mod_cast neg_injective e

theorem wronskian_ne {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) (hne : P≠Q) :
    W P Q ≠ 0 := by
  intro hz
  have hl := equal_degree hp.ne_zero hq.ne_zero hz
  have hd : P.degree = Q.degree := by
    rw [degree_eq_natDegree hp.ne_zero,degree_eq_natDegree hq.ne_zero,hl]
  have lt := natDegree_lt_natDegree (sub_ne_zero.mpr hne)
    (degree_sub_lt_right hd hq.ne_zero (hp.trans hq.symm))
  have he : W (P-Q) Q=0 := by
    unfold W at *
    rw [derivative_sub]
    linear_combination hz
  exact lt.ne (equal_degree (sub_ne_zero.mpr hne) hq.ne_zero he)

lemma wronskian_degree {P Q : Poly} (hp : P≠0) (hq : Q≠0)
    (hl : P.natDegree=Q.natDegree) (hd : 0<Q.natDegree) (hw : W P Q≠0) :
    (W P Q).natDegree + 2 ≤ 2*Q.natDegree := by
  have h1 := derivative_ne_zero.mpr (show P.natDegree ≠ 0 by omega)
  have h2 := derivative_ne_zero.mpr hd.ne'
  have e₁ := mul_ne_zero h1 hq
  have e₂ := mul_ne_zero hp h2
  have deg : (derivative P*Q).degree = (P*derivative Q).degree := by
    rw [degree_eq_natDegree e₁,degree_eq_natDegree e₂,natDegree_mul h1 hq,
      natDegree_mul hp h2,natDegree_derivative,natDegree_derivative,hl,Nat.add_comm]
  have lc : (derivative P*Q).leadingCoeff = (P*derivative Q).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_derivative,hl]
    ring
  have lt := natDegree_lt_natDegree hw (degree_sub_lt_left deg e₁ lc)
  rw [natDegree_mul h1 hq,natDegree_derivative] at lt
  omega

lemma large_eq {P Q : Poly} {s : ℚ} (hp : eval s P ≠ 0) (hq : eval s Q ≠ 0)
    (hw : eval s (W P Q) ≠ 0) :
    (half P s-half Q s)/(L P s-L Q s) - L Q s = large P Q s := by
  have hx : L P s-L Q s = eval s (W P Q)/(eval s P*eval s Q) := by
    simp only [L,W,eval_sub,eval_mul]
    field_simp
  have h' : derivative (W P Q) =
      derivative (derivative P)*Q - P*derivative (derivative Q) := by
    rw [W,derivative_sub,derivative_mul,derivative_mul]
    ring
  rw [large,hx]
  congr 1
  rw [L,h',eval_sub,eval_mul,eval_mul,half,half]
  field_simp

theorem large_limit {P Q : Poly} (hp : P.Monic) (hq : Q.Monic) (hne : P≠Q)
    (hl : P.natDegree=Q.natDegree) (hd : 0<Q.natDegree) :
    ∃ c : ℚ, 1≤c ∧ Tendsto (fun t => t*large P Q (-t)) atTop (𝓝 c) := by
  have hw := wronskian_ne hp hq hne
  have h := wronskian_degree hp.ne_zero hq.ne_zero hl hd hw
  refine ⟨-((W P Q).natDegree:ℚ)/2-(-(Q.natDegree:ℚ)),?_,?_⟩
  · have he : ((W P Q).natDegree:ℚ)+2 ≤ 2*Q.natDegree := by exact_mod_cast h
    linarith
  simp only [large,mul_sub,←mul_div_assoc]
  exact ((at_minus hw).div_const 2).sub (at_minus hq.ne_zero)

theorem short_limit {P Q : Poly} (hp : P≠0) (hq : Q≠0)
    (hl : P.natDegree+1=Q.natDegree) :
    Tendsto (fun t => t*short P Q (-t)) atTop (𝓝 1) := by
  have e : -(P.natDegree:ℚ)-(-(Q.natDegree:ℚ))=1 := by
    rw [←hl,Nat.cast_add,Nat.cast_one]
    ring
  have h := (at_minus hp).sub (at_minus hq)
  rw [e] at h
  simpa only [short,mul_sub] using h

end D7.Ratio
