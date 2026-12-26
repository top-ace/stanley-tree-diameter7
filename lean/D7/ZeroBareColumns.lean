import D7.ZeroBareStar

/-!
# Two polynomials for a star with a distinguished leaf

The inner indeterminate is Y and the outer one is Z. Removing the
factor (1-Y)/(Z-1) at each child leaves two linear polynomials in Z,
with the same nonzero leading coefficient. At Y=1 one distinguishes
the two products by evaluating at Z=1.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def geometric (p : ℕ) : R := ∑ i ∈ Finset.range p, X^i

lemma geometric_identity (p : ℕ) : (1-X)*geometric p = 1-X^p := mul_neg_geom_sum _ _

lemma geometric_one (p : ℕ) : eval 1 (geometric p) = (p:ℚ) := by
  simp [geometric,eval_finsetSum,eval_pow]

lemma geometric_ne {p : ℕ} (hp : 0 < p) : geometric p ≠ 0 := by
  intro e
  have h := geometric_one p
  rw [e,eval_zero] at h
  exact (Nat.cast_ne_zero.mpr hp.ne') h.symm

def reducedColumn (w : R) (p : ℕ) : B := X*C (geometric p) - C (geometric p + w * X^p)

def reducedProduct (w : R) (M : Weights) : B := (M.map (reducedColumn w)).prod

def geometricProduct (M : Weights) : R := (M.map geometric).prod

lemma reduced_cons (w : R) (p : ℕ) (M : Weights) :
    reducedProduct w (p ::ₘ M) = reducedColumn w p * reducedProduct w M := by
  simp [reducedProduct]

lemma geometric_product_cons (p : ℕ) (M : Weights) :
    geometricProduct (p ::ₘ M) = geometric p * geometricProduct M := by
  simp [geometricProduct]

lemma geometric_product_ne {M : Weights} (h : Positive M) : geometricProduct M ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro k
  obtain ⟨p,hp,he⟩ := Multiset.mem_map.mp k
  exact geometric_ne (h p hp) he

lemma reduced_column_top (w : R) {p : ℕ} (hp : 0 < p) :
    (reducedColumn w p).natDegree = 1 ∧ (reducedColumn w p).leadingCoeff = geometric p := by
  have hn : (X*C (geometric p) : B).natDegree = 1 := by
    rw [natDegree_mul_C (geometric_ne hp),natDegree_X]
  have lt : (C (geometric p + w * X^p) : B).natDegree < (X*C (geometric p) : B).natDegree := by
    rw [natDegree_C,hn];omega
  rw [reducedColumn,natDegree_sub_eq_left_of_natDegree_lt lt,hn,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree lt),leadingCoeff_mul,
    leadingCoeff_X,leadingCoeff_C,one_mul]
  exact ⟨rfl,rfl⟩

lemma reduced_top (w : R) {M : Weights} (h : Positive M) :
    (reducedProduct w M).natDegree = M.card ∧
      (reducedProduct w M).leadingCoeff = geometricProduct M := by
  induction M using Multiset.induction_on with
  | empty => simp [reducedProduct,geometricProduct]
  | cons p M ih =>
    have hp := h p (Multiset.mem_cons_self ..)
    have ht : Positive M := fun i hi => h i (Multiset.mem_cons_of_mem hi)
    obtain ⟨a,b⟩ := reduced_column_top w hp
    obtain ⟨c,d⟩ := ih ht
    have he : reducedColumn w p ≠ 0 := by
      rw [←leadingCoeff_ne_zero,b];exact geometric_ne hp
    have hf : reducedProduct w M ≠ 0 := by
      rw [←leadingCoeff_ne_zero,d];exact geometric_product_ne ht
    rw [reduced_cons,geometric_product_cons,natDegree_mul he hf,leadingCoeff_mul,
      a,b,c,d,Multiset.card_cons,add_comm]
    exact ⟨rfl,rfl⟩

lemma reduced_ne (w : R) {M : Weights} (h : Positive M) : reducedProduct w M ≠ 0 := by
  rw [←leadingCoeff_ne_zero,(reduced_top w h).2]
  exact geometric_product_ne h

def unitY : B →+* R := mapRingHom (evalRingHom 1)

lemma unitY_C (a : R) : unitY (C a) = C (eval 1 a) := map_C _

lemma unitY_X : unitY X = X := map_X _

lemma unitY_coefficient (p : B) (j : ℕ) : (unitY p).coeff j = eval 1 (p.coeff j) :=
  coeff_map _ _

lemma unitY_column (w : R) (p : ℕ) :
    eval 1 (unitY (reducedColumn w p)) = -eval 1 w := by
  rw [reducedColumn,_root_.map_sub,_root_.map_mul,unitY_X,unitY_C,unitY_C,
    eval_sub,eval_mul,eval_X,eval_C,eval_C,eval_add,eval_mul,eval_X_pow,one_pow]
  ring

lemma unitY_product (w : R) (M : Weights) :
    eval 1 (unitY (reducedProduct w M)) = (-eval 1 w)^M.card := by
  induction M using Multiset.induction_on with
  | empty => simp [reducedProduct]
  | cons p M ih =>
    rw [reduced_cons,_root_.map_mul,eval_mul,unitY_column,ih,Multiset.card_cons,pow_succ']

end D7.Zero
