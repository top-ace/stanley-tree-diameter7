import D7.StateVariation

/-!
# Rational variations at the forced-zero limit

Write g = 1/t and z = (1+yt)/(1+t). The value at t=0 and the
linear coefficient divided by y-1 can be read without substituting
at any pole. The certificates below consist of two ordinary
polynomials, with a denominator nonzero at zero.
-/

noncomputable section
namespace D7.State
open Polynomial

def tangent (y : ℚ) (f : ℚ → ℚ) (a d : ℚ) : Prop :=
  ∃ P Q : ℚ[X], eval 0 Q ≠ 0 ∧
    (∀ t : ℚ, 0 < t → f t * eval t Q = eval t P) ∧
    eval 0 P = a * eval 0 Q ∧
    P.coeff 1 = a * Q.coeff 1 + (y-1)*d*eval 0 Q

variable {y : ℚ} {f g : ℚ → ℚ} {a b d e : ℚ}

lemma tangent.unique (hf : tangent y f a d) (hg : tangent y g b e)
    (hy : 1 < y) (h : ∀ t, 0 < t → f t = g t) : a = b ∧ d = e := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  have eq : P*V = U*Q := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro t ht
    change eval t _ = eval t _
    rw [eval_mul,eval_mul,←hP t ht,←hU t ht,h t ht]
    ring
  have ev := congrArg (eval 0) eq
  rw [eval_mul,eval_mul,h₀,k₀,mul_assoc,mul_assoc,mul_comm (eval 0 V)] at ev
  have same := mul_right_cancel₀ (mul_ne_zero hQ hV) ev
  subst b
  refine ⟨rfl,?_⟩
  have ec := congrArg (fun p : ℚ[X] => p.coeff 1) eq
  change (P*V).coeff 1 = (U*Q).coeff 1 at ec
  rw [linear_product,linear_product,h₀,k₀,h₁,k₁] at ec
  apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy.ne') (mul_ne_zero hQ hV))
  linear_combination ec

lemma tangent.add (hf : tangent y f a d) (hg : tangent y g b e) :
    tangent y (fun t => f t + g t) (a+b) (d+e) := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  refine ⟨P*V+U*Q,Q*V,?_,?_,?_,?_⟩
  · rw [eval_mul]; exact mul_ne_zero hQ hV
  · intro t ht
    rw [eval_add,eval_mul,eval_mul,eval_mul,←hP t ht,←hU t ht]
    ring
  · rw [eval_add,eval_mul,eval_mul,eval_mul,h₀,k₀]
    ring
  rw [coeff_add,linear_product,linear_product,linear_product,eval_mul,h₀,k₀,h₁,k₁]
  ring

lemma tangent.mul (hf : tangent y f a d) (hg : tangent y g b e) :
    tangent y (fun t => f t * g t) (a*b) (d*b+a*e) := by
  obtain ⟨P,Q,hQ,hP,h₀,h₁⟩ := hf
  obtain ⟨U,V,hV,hU,k₀,k₁⟩ := hg
  refine ⟨P*U,Q*V,?_,?_,?_,?_⟩
  · rw [eval_mul]; exact mul_ne_zero hQ hV
  · intro t ht
    rw [eval_mul,eval_mul,←hP t ht,←hU t ht]
    ring
  · rw [eval_mul,eval_mul,h₀,k₀]
    ring
  rw [linear_product,linear_product,eval_mul,h₀,k₀,h₁,k₁]
  ring

lemma tangent.constant (y a : ℚ) : tangent y (fun _ => a) a 0 :=
  ⟨C a,1,by simp,by simp,by simp,by simp [coeff_one]⟩

lemma tangent.scale (a : ℚ) (hg : tangent y g b e) :
    tangent y (fun t => a*g t) (a*b) (a*e) := by
  simpa only [zero_mul,zero_add] using (tangent.constant y a).mul hg

lemma tangent.power (hf : tangent y f 1 d) (n : ℕ) :
    tangent y (fun t => f t ^ n) 1 (n*d) := by
  induction n with
  | zero => simpa using tangent.constant y 1
  | succ n ih =>
    simpa only [pow_succ,one_mul,mul_one,Nat.cast_succ,add_mul] using ih.mul hf

lemma tangent.multisum {α : Type} {f : ℚ → α → ℚ} {a d : α → ℚ}
    (s : Multiset α) (h : ∀ i ∈ s, tangent y (fun t => f t i) (a i) (d i)) :
    tangent y (fun t => (s.map (f t)).sum) (s.map a).sum (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using tangent.constant y 0
  | cons i s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons] using
      (h i (Multiset.mem_cons_self _ _)).add (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma tangent.multiprod {α : Type} {f : ℚ → α → ℚ} {d : α → ℚ}
    (s : Multiset α) (h : ∀ i ∈ s, tangent y (fun t => f t i) 1 (d i)) :
    tangent y (fun t => (s.map (f t)).prod) 1 (s.map d).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using tangent.constant y 1
  | cons i s ih =>
    simpa only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,mul_one,one_mul] using
      (h i (Multiset.mem_cons_self _ _)).mul (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end D7.State

