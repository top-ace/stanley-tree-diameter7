import D7.RowRecUniform

/-!
# Normalization by the distinguished size

The map P(v) ↦ a^(-n)P(av) is indexed by the assigned degree.
Multiplication adds the indices; deletion of the constant lowers the
index by one. Therefore the full-cost relation survives normalization.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def scale (a : ℚ) (n : ℕ) (P : Poly) : Poly := C ((a^n)⁻¹)*P.comp (C a*X)

lemma scale_mul (a : ℚ) (n m : ℕ) (P Q : Poly) :
    scale a (n+m) (P*Q)=scale a n P*scale a m Q := by
  simp only [scale,mul_comp,pow_add,mul_inv_rev,map_mul]
  ring

lemma scale_pow (a : ℚ) (n m : ℕ) (P : Poly) :
    scale a (n*m) (P^n)=(scale a m P)^n := by
  simp only [scale,pow_comp,mul_pow,←map_pow,inv_pow,←pow_mul,Nat.mul_comm n m]

lemma scale_lin (a : ℚ) (ha : a≠0) (p : ℕ) :
    scale a 1 (lin p)=Low.lin ((p:ℚ)/a) := by
  rw [scale,lin,Low.lin,add_comp,X_comp,C_comp,pow_one,mul_add,←mul_assoc,
    ←map_mul,inv_mul_cancel₀ ha,map_one,one_mul,←map_mul,div_eq_inv_mul]

lemma scale_lin_pow (a : ℚ) (ha : a≠0) (p k : ℕ) :
    scale a k (lin p^k)=Low.lin ((p:ℚ)/a)^k := by
  have h := scale_pow a k 1 (lin p)
  rwa [Nat.mul_one,scale_lin a ha p] at h

lemma scale_X (a : ℚ) (ha : a≠0) : scale a 1 X=X := by
  rw [scale,pow_one,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul]

lemma scale_sub (a : ℚ) (n : ℕ) (P : Poly) :
    scale a n (P-C (eval 0 P))=scale a n P-C (eval 0 (scale a n P)) := by
  simp [scale,sub_comp,mul_sub,eval_mul,eval_comp]

lemma scale_div (a : ℚ) (ha : a≠0) (n : ℕ) (P : Poly) :
    scale a n P.divX=(scale a (n+1) P).divX := by
  apply mul_right_cancel₀ (show (X:Poly)≠0 from X_ne_zero)
  rw [undiv,←scale_sub,←undiv P,scale_mul,scale_X a ha]

lemma scale_dvd {D Q : Poly} (h : D ∣ Q-C (eval 0 Q))
    (a : ℚ) (ha : a≠0) (n d : ℕ) :
    scale a n D ∣ scale a d Q-C (eval 0 (scale a d Q)) := by
  rw [←scale_sub,scale,scale]
  obtain ⟨R,he⟩ := h
  rw [he,mul_comp]
  have h₀ : C (a^n)⁻¹*C (a^n)=(1:Poly) := by
    rw [←map_mul,inv_mul_cancel₀ (pow_ne_zero n ha),map_one]
  refine ⟨C (a^n)*C (a^d)⁻¹*R.comp (C a*X),?_⟩
  linear_combination -C (a^d)⁻¹*D.comp (C a*X)*R.comp (C a*X)*h₀

lemma Forced.normalized {D N Q U : Poly} (e : Forced D N Q U)
    (a : ℚ) (ha : a≠0) (n m d : ℕ) :
    Forced (scale a n D) (scale a m N) (scale a d Q) (scale a n U) := by
  obtain ⟨h,c,hc,eq⟩ := e
  refine ⟨scale_dvd h a ha n d,(a^n)⁻¹*c*a^m,mul_ne_zero
    (mul_ne_zero (inv_ne_zero (pow_ne_zero n ha)) hc) (pow_ne_zero m ha),?_⟩
  have h₀ : C (a^m)*C (a^m)⁻¹=(1:Poly) := by
    rw [←map_mul,mul_inv_cancel₀ (pow_ne_zero m ha),map_one]
  rw [eq,scale,scale,scale,add_comp,mul_comp,C_comp,map_mul,map_mul]
  linear_combination -C (a^n)⁻¹*C c*N.comp (C a*X)*h₀

lemma scale_unit (a : ℚ) (ha : a≠0) (n : ℕ) (P : Poly) :
    scale a n (P+C (a^n))=scale a n P+1 := by
  rw [scale,scale,add_comp,C_comp,mul_add,←map_mul,inv_mul_cancel₀ (pow_ne_zero n ha),map_one]

end D7.RowRec
