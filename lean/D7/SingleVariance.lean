import D7.SingleRatio

/-! # Removing the double pole by multiplication with the local parameter squared -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open D7.Zero

variable {F : Type} [Field F] {w : F}

lemma variance_fraction (h : w≠1) : variance (response w)*(w-1)^2= -w := by
  unfold variance response
  field_simp
  ring

lemma flat_off {P : Polynomial F} (ne : P.coeff 0≠1) :
    Ratio (varY F^2 *variance (response (embedY F P))) 0 0 := by
  have hn : embedY F P≠1 := by
    rw [←map_one (embedY F)]
    apply (embedY_inj _).ne
    rintro rfl
    exact ne (by simp)
  refine ⟨X^2*(-P),(P-1)^2,?_,?_,?_,?_⟩
  · rw [pow_two,zero_product_coeff,coeff_sub]
    simpa using mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ne)
  · rw [map_pow,map_sub,map_one,mul_assoc,variance_fraction hn,map_mul,map_pow,map_neg]
    rfl
  · simp
  simp [coeff_X_pow_mul']

lemma binomial_half (F : Type) [Field F] (n : ℕ) :
    2*((n.choose 2:F))=(n:F)*((n:F)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ.choose 2=n.choose 1+n.choose 2 from Nat.choose_succ_succ _ _,
      Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination ih

def localFactor (F : Type) [Field F] (n : ℕ) :=
  divX ((1+X : Polynomial F)^n-1)

lemma local_mul (F : Type) [Field F] (n : ℕ) :
    localFactor F n*X=(1+X)^n-1 := by
  have h := divX_mul_X_add ((1+X : Polynomial F)^n-1)
  rw [coeff_zero_eq_eval_zero] at h
  simpa [localFactor] using h

lemma local_square (F : Type) [Field F] (n : ℕ) :
    ((localFactor F n)^2).coeff 0=(n:F)^2 ∧
    ((localFactor F n)^2).coeff 1=(n:F)^2*((n:F)-1) := by
  have k : (localFactor F n).coeff 0=n := by
    simp [localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
  have d : (localFactor F n).coeff 1=n.choose 2 := by
    simp [localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
  rw [pow_two,zero_product_coeff,one_product_coeff,k,d,pow_two]
  refine ⟨rfl,?_⟩
  linear_combination (n:F)*binomial_half F n

lemma flat_on [CharZero F] {n : ℕ} (hp : 0<n) :
    Ratio (varY F^2 * variance (response (embedY F ((1+X)^n)))) (-1/(n:F)^2) (-1/(n:F)^2) := by
  have hn : (n:F)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have non : embedY F ((1+X)^n)≠1 := by
    rw [←map_one (embedY F)]
    apply (embedY_inj F).ne
    intro h
    have d := congrArg (fun p : Polynomial F => p.coeff 1) h
    exact hn (by simpa [coeff_one_add_X_pow,coeff_one] using d)
  obtain ⟨u,v⟩ := local_square F n
  refine ⟨-((1+X)^n),(localFactor F n)^2,by rw [u];exact pow_ne_zero _ hn,?_,?_,?_⟩
  · rw [mul_comm _ (variance _),mul_assoc]  
    rw [map_pow (embedY F) (localFactor F n),show varY F=embedY F X by rfl,←mul_pow,←map_mul,mul_comm X,
      local_mul,map_sub,map_one,variance_fraction non,map_neg]
  · rw [u,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    simp [coeff_one_add_X_pow]
  rw [u,v,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  simp [coeff_one_add_X_pow]
  ring

end D7.Single
