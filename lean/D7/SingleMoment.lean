import D7.SingleShift

/-! # Second coefficients with the third state absent -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] {b d l m q r w : K} {P Q : Polynomial K}

def line (r : K) := C (-1:K)+X*C r
def variance (q : K) := q*(1-q)

lemma scaled_constant (d : K) : TwoTerms (C d) d 0 0 := by
  constructor <;> simp

lemma minus_line (r : K) : TwoTerms (line r) (-1) (-r) (-(r^2)) := by
  simpa [line] using linear_terms (neg_ne_zero.mpr (one_ne_zero (α:=K))) r

lemma mix_moment (h : TwoTerms P b l q) (k : TwoTerms Q (-(b*w)) m r) (hw : w≠1) :
    TwoTerms (P+Q) ((1-w)*b) (l+response w*(m-l))
    (q+response w*(r-q)+variance (response w)*(m-l)^2) := by
  have hw' : (1-w)*response w= -w := by
    rw [response,←neg_sub w 1,neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hw)]
  constructor
  · rw [coeff_add,h.base,k.base];ring
  · rw [coeff_add,h.slope,k.slope]
    linear_combination -b*(m-l)*hw'
  rw [coeff_add,mul_add,h.twice,k.twice,variance]
  linear_combination -b*(m^2+r-l^2-q)*hw'

lemma combine_moment (h : TwoTerms P b l q) (k : TwoTerms Q b m r) (hw : w≠1) (a : K) :
    TwoTerms (P+line a*C w*Q) ((1-w)*b) (l+response w*(m-l-a))
    (q+response w*(r-q-a^2)+variance (response w)*(m-l-a)^2) := by
  have f := ((minus_line a).mul (scaled_constant w)).mul k
  rw [show -1*w*b= -(b*w) by ring] at f
  have e := mix_moment h f hw
  rw [show -a+0+m-l=m-l-a by ring,show -(a^2)+0+r-q=r-q-a^2 by ring] at e
  exact e

def tipSquare (z : K) (c : Row) := (c.map fun i => (response (z^i))^2).sum
def rowPoly (r z : K) (c : Row) := State.terminalProd (line r) (C z) c

lemma one_tip (r w : K) (h : w≠1) :
    TwoTerms (1+line r*C w) (1-w) (-r*response w) (-(r^2)*(response w)^2) := by
  have e := combine_moment (scaled_constant (1:K)) (scaled_constant 1) h r
  rw [map_one,mul_one,mul_one] at e
  convert e using 1
  · ring
  unfold variance
  ring

lemma row_moment (r z : K) (hz : ∀ n : ℕ, 0<n → z^n≠1)
    {c : Row} (h : ∀ i ∈ c, 0 < i) :
    TwoTerms (rowPoly r z c) (startMass z c) (-r*tipShares z c) (-(r^2)*tipSquare z c) := by
  have f := two_terms_prod (p:=fun i : ℕ => 1+line r*C (z^i)) (b:=fun i => 1-z^i)
    (l:=fun i => -r*response (z^i)) (q:=fun i => -(r^2)*(response (z^i))^2) c
    (fun i hi => one_tip r (z^i) (hz i (h i hi)))
  simpa only [rowPoly,State.terminalProd,map_pow,Multiset.sum_map_mul_left,startMass,tipShares,tipSquare]
    using f

end D7.Single
