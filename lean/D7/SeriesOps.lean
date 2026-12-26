import D7.ShiftSupport
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.LinearCombination

/-!
# Initial coefficients in the multivariate power series ring

The order dual on the indices gives priority to the largest differing
index. The small lemmas here relate the coefficient formulation used
for the marked partitions to Mathlib's multiplicative lexicographic order.
-/

noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.SeriesOps
open Initial

abbrev PS := MvPowerSeries ℕᵒᵈ ℚ
abbrev MP := MvPolynomial ℕᵒᵈ ℚ
def y (i : ℕ) : PS := X (toDual i)
def Y (i : ℕ) : PS := (1 + y i)⁻¹
def ratio (i : ℕᵒᵈ) : PS := (1 + y (ofDual i)) * Y (ofDual i+1)

variable {a b : PS} {m n : Mon} {c d : ℚ}

lemma at_coeff (ha : InitialTerm a m c) : MvPowerSeries.coeff m a = c := ha.1

lemma order_eq (ha : InitialTerm a m c) : a.lexOrder = ↑(toLex m) := by
  apply le_antisymm
  · exact lexOrder_le_of_coeff_ne_zero (by rw [at_coeff ha]; exact ha.2.1)
  apply le_lexOrder_iff.mpr
  intro n h
  exact ha.2.2 n (WithTop.coe_lt_coe.mp h)

lemma before (ha : InitialTerm a m c) (lt : toLex n < toLex m) :
    MvPowerSeries.coeff n a = 0 := ha.2.2 n lt

theorem times (ha : InitialTerm a m c) (hb : InitialTerm b n d) :
    InitialTerm (a*b : PS) (m+n) (c*d) := by
  refine ⟨?_,mul_ne_zero ha.2.1 hb.2.1,?_⟩
  · change MvPowerSeries.coeff (m+n) (a*b : PS) = c*d
    rw [coeff_mul_of_add_lexOrder (order_eq ha) (order_eq hb),at_coeff ha,at_coeff hb]
  intro r hr
  apply coeff_eq_zero_of_lt_lexOrder (φ:=a*b) (d:=r)
  rw [lexOrder_mul,order_eq ha,order_eq hb,←WithTop.coe_add,←toLex_add]
  exact WithTop.coe_lt_coe.mpr hr

lemma constant (he : constantCoeff a=c) (hc : c≠0) : InitialTerm a 0 c := by
  refine ⟨he,hc,?_⟩
  intro n hn
  obtain ⟨i,_,lt⟩ := Finsupp.Lex.lt_iff.mp hn
  exact False.elim (Nat.not_lt_zero (n i) lt)

lemma start_var (i : ℕ) : InitialTerm (y i) (Finsupp.single (toDual i) 1) 1 := by
  refine ⟨?_,one_ne_zero,?_⟩
  · change MvPowerSeries.coeff _ (X _ : PS) = _
    rw [coeff_X,ite_eq_left rfl]
  intro n hn
  change MvPowerSeries.coeff _ (X _ : PS) = _
  rw [coeff_X,ite_eq_right (fun e => hn.ne (congrArg toLex e))]

lemma start_inv (i : ℕ) : InitialTerm (Y i) 0 1 :=
  constant (by simp [Y,y]) one_ne_zero

lemma subtract_later (ha : InitialTerm a m c) (hb : InitialTerm b n d)
    (lt : toLex m < toLex n) : InitialTerm (a-b : PS) m c := by
  refine ⟨?_,ha.2.1,?_⟩
  · change MvPowerSeries.coeff m (a-b) = _
    rw [map_sub,at_coeff ha,before hb lt,sub_zero]
  intro r hr
  change MvPowerSeries.coeff r (a-b) = _
  rw [map_sub,before ha hr,before hb (hr.trans lt),sub_zero]

lemma start_delta (i : ℕᵒᵈ) :
    InitialTerm (ratio i - 1 : PS) (Finsupp.single i 1) 1 := by
  let k := ofDual i
  have idn : ratio i - 1 = (y k-y (k+1))*Y (k+1) := by
    have e : (1+y (k+1))*Y (k+1) = 1 :=
      MvPowerSeries.mul_inv_cancel _ (by simp [y])
    change (1+y k)*Y (k+1) - 1 = _
    linear_combination e
  have lt : toLex (Finsupp.single (toDual k) 1 : Mon) <
      toLex (Finsupp.single (toDual (k+1)) 1 : Mon) := by
    apply lex_lt (k+1)
    · intro j hj
      have h1 : k≠j := by omega
      unfold expAt
      rw [Finsupp.single_eq_of_ne (show toDual j ≠ toDual k from h1.symm),
        Finsupp.single_eq_of_ne (show toDual j ≠ toDual (k+1) from hj.ne.symm)]
    · simp [expAt]
  rw [idn]
  simpa [k] using times (subtract_later (start_var k) (start_var (k+1)) lt) (start_inv (k+1))

lemma start_power (ha : InitialTerm a (Finsupp.single i 1) 1) (r : ℕ) :
    InitialTerm (a^r : PS) (Finsupp.single i r) 1 := by
  induction r with
  | zero =>
    rw [pow_zero,Finsupp.single_zero]
    exact constant (by simp) one_ne_zero
  | succ r ih =>
    rw [pow_succ,Finsupp.single_add]
    simpa using times ih ha

lemma start_product {I : Type} (s : Finset I) (f : I → PS) (r : I → Mon)
    (h : ∀ i, InitialTerm (f i) (r i) 1) :
    InitialTerm (∏ i ∈ s, f i : PS) (∑ i ∈ s, r i) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact constant (by simp) one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    simpa using times (h i) ih

lemma start_monomial (p : Mon) :
    InitialTerm (∏ i ∈ p.support, (ratio i - 1)^p i : PS) p 1 := by
  have e := start_product p.support (fun i => (ratio i-1)^p i)
    (fun i => Finsupp.single i (p i)) (fun i => start_power (start_delta i) (p i))
  have eq : ∑ i ∈ p.support, Finsupp.single i (p i) = p := Finsupp.sum_single p
  rwa [eq] at e

end D7.SeriesOps
