import D7.RowRecOrient

/-!
# Specializing a rational identity at a regular argument

Only rational expressions in one variable need to be evaluated.
The witnesses remember a denominator which stays nonzero at the
chosen point, without making any choice of a preferred fraction.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (RatY constY varY embedY embedY_ne embedY_inj)

variable {K : Type} [Field K] {r c d : K} {f g : RatY K}

def AtValue (r : K) (f : RatY K) (c : K) : Prop :=
  ∃ p q : K[X], eval r q≠0 ∧ f * embedY K q=embedY K p ∧ eval r p=c * eval r q

lemma at_poly (r : K) (p : K[X]) : AtValue r (embedY K p) (eval r p) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma at_literal (r c : K) : AtValue r (constY c) c := by
  simpa only [eval_C,constY] using at_poly r (C c)

lemma at_var (r : K) : AtValue r (varY K) r := by
  simpa only [eval_X,varY] using at_poly r X

lemma at_zero (r : K) : AtValue r 0 0 := by simpa [constY] using at_literal r 0

lemma at_one (r : K) : AtValue r 1 1 := by simpa [constY] using at_literal r 1

lemma AtValue.unique (a : AtValue r f c) (b : AtValue r f d) : c=d := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  have he : p*k=j*q := by
    apply embedY_inj K
    rw [map_mul,map_mul,←e,←l]
    ring
  have ht := congrArg (eval r) he
  rw [eval_mul,eval_mul,u,v] at ht
  apply mul_right_cancel₀ (mul_ne_zero hq hk)
  linear_combination ht

lemma AtValue.nonzero (a : AtValue r f c) (ne : c≠0) : f≠0 := by
  rintro rfl
  exact ne (a.unique (at_zero r))

lemma AtValue.add (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f+g) (c+d) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  refine ⟨p*k+j*q,q*k,by rw [eval_mul];exact mul_ne_zero hq hk,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,←e,←l]
    ring
  rw [eval_add,eval_mul,eval_mul,eval_mul,u,v]
  ring

lemma AtValue.neg (a : AtValue r f c) : AtValue r (-f) (-c) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  exact ⟨-p,q,hq,by rw [map_neg,neg_mul,e],by rw [eval_neg,neg_mul,u]⟩

lemma AtValue.sub (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f-g) (c-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact a.add b.neg

lemma AtValue.mul (a : AtValue r f c) (b : AtValue r g d) : AtValue r (f*g) (c*d) := by
  obtain ⟨p,q,hq,e,u⟩ := a
  obtain ⟨j,k,hk,l,v⟩ := b
  refine ⟨p*j,q*k,by rw [eval_mul];exact mul_ne_zero hq hk,?_,?_⟩
  · rw [map_mul,map_mul,←e,←l]
    ring
  rw [eval_mul,eval_mul,u,v]
  ring

lemma AtValue.inv (a : AtValue r f c) (ne : c≠0) : AtValue r f⁻¹ c⁻¹ := by
  have hn := a.nonzero ne
  obtain ⟨p,q,hq,e,u⟩ := a
  exact ⟨q,p,by rw [u]; exact mul_ne_zero ne hq,by rw [←e,inv_mul_cancel_left₀ hn],
    by rw [u,inv_mul_cancel_left₀ ne]⟩

lemma AtValue.div (a : AtValue r f c) (b : AtValue r g d) (ne : d≠0) :
    AtValue r (f/g) (c/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul (b.inv ne)

lemma AtValue.pow (a : AtValue r f c) (i : ℕ) : AtValue r (f^i) (c^i) := by
  induction i with
  | zero => simpa using at_one r
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul a

lemma at_sum {I : Type} (s : Multiset I) (u : I → RatY K) (v : I → K)
    (h : ∀ i∈s, AtValue r (u i) (v i)) : AtValue r (s.map u).sum (s.map v).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_zero r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self ..)).add (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

end D7.RowRec
