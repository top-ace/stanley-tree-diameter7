import D7.SingleSignal

/-! # Constant and linear coefficients at a regular rational specialization -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open D7.Zero

variable {F : Type} [Field F]

def Ratio (f : RatY F) (a b : F) : Prop :=
  ∃ p q : Polynomial F, q.coeff 0≠0 ∧ f*embedY F q=embedY F p ∧
    p.coeff 0=a*q.coeff 0 ∧ p.coeff 1=b*q.coeff 0+a*q.coeff 1

variable {f g : RatY F} {a b c d : F}

lemma polynomial_ratio (p : Polynomial F) : Ratio (embedY F p) (p.coeff 0) (p.coeff 1) :=
  ⟨p,1,by simp,by simp,by simp,by simp [coeff_one]⟩

lemma fixed_ratio (a : F) : Ratio (constY a) a 0 := by
  simpa [constY] using polynomial_ratio (C a)

lemma zero_ratio (F : Type) [Field F] : Ratio (0:RatY F) 0 0 := by
  simpa using polynomial_ratio (0:Polynomial F)

lemma Ratio.add (h : Ratio f a b) (k : Ratio g c d) : Ratio (f+g) (a+c) (b+d) := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  refine ⟨p*s+r*q,q*s,by rw [zero_product_coeff];exact mul_ne_zero m n,?_,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,←e,←t];ring
  · rw [coeff_add,zero_product_coeff,zero_product_coeff,zero_product_coeff,u,w];ring
  rw [coeff_add,one_product_coeff,one_product_coeff,zero_product_coeff,one_product_coeff,u,v,w,x]
  ring

lemma Ratio.mul (h : Ratio f a b) (k : Ratio g c d) : Ratio (f*g) (a*c) (a*d+b*c) := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  refine ⟨p*r,q*s,by rw [zero_product_coeff];exact mul_ne_zero m n,?_,?_,?_⟩
  · rw [map_mul,map_mul,←e,←t];ring
  · rw [zero_product_coeff,zero_product_coeff,u,w];ring
  rw [one_product_coeff,zero_product_coeff,one_product_coeff,u,v,w,x]
  ring

lemma Ratio.sub (h : Ratio f a b) (k : Ratio g c d) : Ratio (f-g) (a-c) (b-d) := by
  simpa [sub_eq_add_neg,constY] using h.add ((fixed_ratio (-1)).mul k)

lemma Ratio.unique (h : Ratio f a b) (k : Ratio f c d) : a=c ∧ b=d := by
  obtain ⟨p,q,m,e,u,v⟩ := h
  obtain ⟨r,s,n,t,w,x⟩ := k
  have eq : p*s=r*q := by
    apply embedY_inj F
    rw [map_mul,map_mul,←e,←t];ring
  have z : a=c := by
    have g := congrArg (fun l : Polynomial F => l.coeff 0) eq
    simp only [zero_product_coeff,u,w] at g
    apply mul_right_cancel₀ (mul_ne_zero m n)
    linear_combination g
  subst c
  refine ⟨rfl,?_⟩
  have g := congrArg (fun l : Polynomial F => l.coeff 1) eq
  simp only [one_product_coeff,u,v,w,x] at g
  apply mul_right_cancel₀ (mul_ne_zero m n)
  linear_combination g

end D7.Single
