import D7.ZeroShortRecover

/-!
# One comparison for all repeated-weight patterns of a four-vertex path

The vertex aggregates annihilate a constant, a linear and a squared
weight, and also the weight complementary to a vertex. In the first
variation this leaves only the sums on adjacent pairs and the two
connected triples. The largest exponent determines the sum of the
endpoint differences, including the case of four equal weights.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {K : Type} [Field K]

def pathTerm (x y z w l c d r : K) :=
  x*y*(l+c) + y*z*(c+d) + z*w*(d+r) + x*y*z*r + y*z*w*l

def pathEquation (p a b q : ℕ) (l c d r : K) : Polynomial K :=
  X^(p+a)*C (l+c) + X^(a+b)*C (c+d) + X^(b+q)*C (d+r) +
  X^(p+a+b)*C r + X^(a+b+q)*C l

lemma reverse_equation (p a b q : ℕ) (l c d r : K) :
    pathEquation q b a p r d c l = pathEquation p a b q l c d r := by
  simp only [pathEquation,pow_add,map_add]
  ring

lemma top_endpoint {p a b q : ℕ} {l c d r : K} (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (h : p ≤ q) (e : pathEquation p a b q l c d r = 0) :
    (if p=q then r else 0) + l = 0 := by
  have k := congrArg (fun f : Polynomial K => f.coeff (a+b+q)) e
  have eq : a+b+q=p+a+b ↔ p=q := by omega
  simp only [pathEquation,coeff_add,coeff_mul_C,coeff_X_pow,coeff_zero,ite_true,
    ite_eq_right (by omega : a+b+q ≠ p+a),ite_eq_right (by omega : a+b+q ≠ a+b),
    ite_eq_right (by omega : a+b+q ≠ b+q),eq,zero_mul,one_mul,zero_add] at k
  simpa [ite_mul] using k

lemma short_end_balance {p a b q : ℕ} {c d r : K}
    (hp : 0<p) (hb : 0<b)
    (h : q < p+a ∨ d+r=0)
    (e : pathEquation p a b q 0 c d r = 0) : r = 0 := by
  have k := congrArg (fun f : Polynomial K => f.coeff (p+a+b)) e
  simp only [pathEquation,coeff_add,coeff_mul_C,coeff_X_pow,coeff_zero,ite_true,
    ite_eq_right (by omega : p+a+b ≠ p+a),ite_eq_right (by omega : p+a+b ≠ a+b),
    zero_mul,mul_zero,one_mul,zero_add,add_zero] at k
  rcases h with h|h
  · rwa [ite_eq_right (by omega : p+a+b ≠ b+q),zero_mul,zero_add] at k
  rwa [h,mul_zero,zero_add] at k

lemma left_endpoint_balance {p a b q : ℕ} {l c d r : K}
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (hq : 0<q) (h : p ≤ q)
    (total : l+c+d+r = 0)
    (weights : ∀ k, (if k=p then l else 0) + (if k=a then c else 0) +
      (if k=b then d else 0) + (if k=q then r else 0) = 0)
    (e : pathEquation p a b q l c d r = 0) : l+r=0 := by
  have k := top_endpoint ha hb hq h e
  rcases h.eq_or_lt with eq|lt
  · rw [ite_eq_left eq] at k
    exact (add_comm _ _).trans k
  rw [ite_eq_right lt.ne,zero_add] at k
  subst l
  rw [zero_add]
  by_cases small : q < p+a
  · exact short_end_balance hp hb (.inl small) e
  have w := weights q
  rw [ite_eq_right lt.ne',ite_eq_right (by omega : q ≠ a),ite_eq_left rfl,zero_add,zero_add] at w
  by_cases eq : q=b
  · rw [ite_eq_left eq] at w
    exact short_end_balance hp hb (.inr w) e
  rwa [ite_eq_right eq,zero_add] at w

lemma endpoint_balance {p a b q : ℕ} {l c d r : K}
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (total : l+c+d+r = 0)
    (weights : ∀ k, (if k=p then l else 0) + (if k=a then c else 0) +
      (if k=b then d else 0) + (if k=q then r else 0) = 0)
    (e : pathEquation p a b q l c d r = 0) : l+r=0 := by
  rcases le_total p q with h|h
  · exact left_endpoint_balance hp ha hb hq h total weights e
  rw [add_comm]
  apply left_endpoint_balance hq hb ha hp h _ _ (by rw [reverse_equation,e])
  · linear_combination total
  intro k
  linear_combination weights k

end D7.Zero
