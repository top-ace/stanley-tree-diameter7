import D7.ZeroSplitFirst

/-!
# Two coefficients of products of ordinary-state factors

The slope and twice the quadratic logarithmic coefficient add under
multiplication. Polynomial identities below define the normalization
without dividing by a vanishing constant.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] {f g : Polynomial K}

lemma zero_product_coeff (f g : Polynomial K) : (f*g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [coeff_zero_eq_eval_zero,eval_mul]

lemma one_product_coeff (f g : Polynomial K) :
    (f*g).coeff 1 = f.coeff 0*g.coeff 1 + f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,
    Finset.Nat.antidiagonal_zero,Finset.sum_singleton]
  rfl

lemma two_product_coeff (f g : Polynomial K) :
    (f*g).coeff 2 = f.coeff 0*g.coeff 2 + (f.coeff 1*g.coeff 1 + f.coeff 2*g.coeff 0) := by
  rw [coeff_mul,Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,
    Finset.Nat.antidiagonal_succ,Finset.sum_cons,Finset.sum_map,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  rfl

structure TwoTerms (f : Polynomial K) (b l q : K) : Prop where
  base : f.coeff 0 = b
  slope : f.coeff 1 = b*l
  twice : 2 * f.coeff 2 = b*(l^2+q)

structure SameTwo (f g : Polynomial K) : Prop where
  base : f.coeff 0 = g.coeff 0
  slope : f.coeff 1 = g.coeff 1
  quad : f.coeff 2 = g.coeff 2

lemma SameTwo.refl (f : Polynomial K) : SameTwo f f := ⟨rfl,rfl,rfl⟩

lemma SameTwo.mul {p q : Polynomial K} (h : SameTwo f g) (k : SameTwo p q) :
    SameTwo (f*p) (g*q) := by
  constructor <;> simp only [zero_product_coeff,one_product_coeff,two_product_coeff,
    h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma TwoTerms.compare [CharZero K] {b l q : K} (hf : TwoTerms f b l q) (hg : TwoTerms g b l q) :
    SameTwo f g := by
  refine ⟨hf.base.trans hg.base.symm,hf.slope.trans hg.slope.symm,?_⟩
  exact mul_left_cancel₀ two_ne_zero (hf.twice.trans hg.twice.symm)

lemma TwoTerms.mul {b c l m q r : K} (hf : TwoTerms f b l q) (hg : TwoTerms g c m r) :
    TwoTerms (f*g) (b*c) (l+m) (q+r) := by
  constructor
  · rw [zero_product_coeff,hf.base,hg.base]
  · rw [one_product_coeff,hf.base,hg.base,hf.slope,hg.slope]
    ring
  rw [two_product_coeff,hf.base,hg.base,hf.slope,hg.slope]
  linear_combination c*hf.twice + b*hg.twice

lemma two_terms_prod {α : Type} {p : α → Polynomial K} {b l q : α → K}
    (M : Multiset α) (h : ∀ i ∈ M, TwoTerms (p i) (b i) (l i) (q i)) :
    TwoTerms (M.map p).prod (M.map b).prod (M.map l).sum (M.map q).sum := by
  induction M using Multiset.induction_on with
  | empty => constructor <;> simp [coeff_one]
  | cons i M ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

def terminalSeries (y z : K) (c : Row) :=
  (c.map fun i => C y + X*C (z^i)).prod

lemma linear_terms {y : K} (hy : y ≠ 0) (v : K) :
    TwoTerms (C y + X*C v) y (y⁻¹*v) (-(y⁻¹)^2 * v^2) := by
  constructor
  · simp
  · simp [mul_inv_cancel_left₀ hy]
  · have h : (C y + X*C v).coeff 2 = (0:K) := by simp
    rw [h]
    ring

lemma terminals_two {y : K} (hy : y ≠ 0) (z : K) (c : Row) :
    TwoTerms (terminalSeries y z c) (y^c.card) (y⁻¹*labelSum z c)
      (-(y⁻¹)^2 * labelSum (z^2) c) := by
  have h := two_terms_prod (p:=fun i => C y + X*C (z^i))
    (b:=fun _ => y) (l:=fun i => y⁻¹*z^i) (q:=fun i => -(y⁻¹)^2*(z^i)^2)
    c (fun i _ => linear_terms hy (z^i))
  have e (i : ℕ) : (z^i)^2=(z^2)^i := by rw [← pow_mul,← pow_mul,mul_comm]
  simpa only [terminalSeries,Multiset.map_const',Multiset.prod_replicate,
    Multiset.sum_map_mul_left,e,labelSum] using h

end D7.Zero
