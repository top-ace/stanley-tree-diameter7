import D7.RowRecProfiles

/-!
# Expanding the columns of the two exact profiles

The factorization of the size product is valid with arbitrary repeated
sizes. Clearing the indicated power then identifies each kernel.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma base_on (L : Multiset ℕ) (S : Finset ℕ) (hs : ∀ p ∈ L, p ∈ S) :
    base L=∏ p ∈ S, lin p^L.count p := by
  induction L using Multiset.induction_on with
  | empty => simp [base,product]
  | cons p L ih =>
    have hp := hs p (Multiset.mem_cons.mpr (Or.inl rfl))
    rw [base_cons,ih (fun q h => hs q (Multiset.mem_cons.mpr (Or.inr h)))]
    have eq (q : ℕ) : lin q^(if q=p then 1 else 0) = if q=p then lin q else 1 := by
      split <;> simp
    simp only [Multiset.count_cons,pow_add,eq,Finset.prod_mul_distrib,Finset.prod_ite_eq',
      ite_eq_left hp]
    rw [mul_comm,lin]

lemma base_product (L : Multiset ℕ) :
    base L=∏ p ∈ L.toFinset, lin p^L.count p :=
  base_on L _ (fun _ => Multiset.mem_toFinset.mpr)

lemma kernel_top {L : Multiset ℕ} {k p : ℕ} {Q : Poly} (hk : k≤L.count p)
    (e : base L = lin p^k*Q) : kernel L k p = Q := by
  apply mul_left_cancel₀ (pow_ne_zero k (show lin p≠0 from X_add_C_ne_zero _))
  rw [kernel_clear L k p hk,e]

variable {L : Multiset ℕ} {k l x y z : ℕ}

lemma pair_base (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l) (hy : L.count y=l) :
    base L=lin x^l * lin y^l := by
  rw [base_product,hs,Finset.prod_pair ne,hx,hy]

lemma pair_column (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l)
    (hy : L.count y=l) (hk : k≤l) (f : ℕ → ℚ) :
    column L k f =
      C (f x)*(lin x^(l-k)*lin y^l) + C (f y)*(lin y^(l-k)*lin x^l) := by
  have hP := pair_base ne hs hx hy
  have hu : kernel L k x=lin x^(l-k)*lin y^l := by
    apply kernel_top (by omega)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hP]
  have hv : kernel L k y=lin y^(l-k)*lin x^l := by
    apply kernel_top (by omega)
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hk,hP,mul_comm]
  rw [column,hs,Finset.sum_pair ne,hu,hv]

lemma triple_base (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hs : L.toFinset={x,y,z}) (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    base L=lin x^2 * lin y^2 * lin z^2 := by
  rw [base_product,hs,Finset.prod_insert (by simp [hxy,hxz] : x ∉ ({y,z} : Finset ℕ)),
    Finset.prod_pair hyz,hx,hy,hz,mul_assoc]

lemma triple_column (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=k) (hy : L.count y=k) (hz : L.count z=k) (f : ℕ → ℚ) :
    column L k f = C (f x)*(lin y^k*lin z^k) + C (f y)*(lin x^k*lin z^k)
      + C (f z)*(lin x^k*lin y^k) := by
  have hn : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  have hp : base L=lin x^k*(lin y^k*lin z^k) := by
    rw [base_product,hs,Finset.prod_insert hn,Finset.prod_pair hyz,hx,hy,hz]
  have hu : kernel L k x=lin y^k*lin z^k := kernel_top hx.ge hp
  have hv : kernel L k y=lin x^k*lin z^k := kernel_top hy.ge (by rw [hp]; ring)
  have hw : kernel L k z=lin x^k*lin y^k := kernel_top hz.ge (by rw [hp]; ring)
  rw [column,hs,Finset.sum_insert hn,Finset.sum_pair hyz,hu,hv,hw,add_assoc]

end D7.RowRec
