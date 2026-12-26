import D7.Realize

/-!
# A cutoff argument independent of the derivative formula

A change of level N does not see the values of labels at least N.
The corresponding linear operator on input polynomials carries a
factor at y_N. After translating the input, every exponent of index
at least N is preserved and the factor at y_N is still present.
-/

noncomputable section
open scoped Classical
open OrderDual MvPolynomial
namespace D7.Cutoff
open Initial SeriesOps

def op (K : Mon → PS) : MP →+ PS where
  toFun P := P.coeff.sum (fun n c => MvPowerSeries.C c * bs n * K n)
  map_zero' := by simp
  map_add' P Q := Finsupp.sum_add_index'
    (f:=P.coeff) (g:=Q.coeff) (h:=fun n c => MvPowerSeries.C c * bs n * K n)
    (fun n => by simp) (fun n u v => by simp [add_mul])

variable (K : Mon → PS)

lemma apply_op (P : MP) : op K P =
    ∑ n ∈ P.support, MvPowerSeries.C (P.coeff n) * bs n * K n := rfl

lemma on_monomial (n : Mon) (c : ℚ) :
    op K (monomial n c) = MvPowerSeries.C c * bs n * K n := by
  exact sum_monomial_eq (b:=fun m a => MvPowerSeries.C a * bs m * K m) (by simp)

lemma bs_single (n : Mon) (i : ℕᵒᵈ) :
    bs (n+Finsupp.single i 1) = bs n * (1+MvPowerSeries.X i) := by
  have h := realize_shift (n+Finsupp.single i 1) 1
  rw [monomial_add_single,pow_one,map_mul,shift,bind₁_X_right] at h
  change realize (shift (monomial n 1) * (1+X i)) = _ at h
  rw [map_mul,realize_shift,map_one,one_mul,one_mul,map_add,map_one] at h
  rw [realize,MvPolynomial.eval₂Hom_X'] at h
  exact h.symm

def ignores (N : ℕ) : Prop :=
  ∀ i : ℕᵒᵈ, N ≤ ofDual i → ∀ n, K (n+Finsupp.single i 1) = K n

variable {N : ℕ}

lemma high_factor (hl : ignores K N) (i : ℕᵒᵈ) (hi : N ≤ ofDual i) (P : MP) :
    op K (P * (X i-1)) = op K P * MvPowerSeries.X i := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    have he : monomial n c * X i = monomial (n+Finsupp.single i 1) c := by
      rw [monomial_add_single,pow_one]
    rw [mul_sub,mul_one,he,map_sub,on_monomial,on_monomial,bs_single,hl i hi]
    ring
  | add p q h j =>
    rw [add_mul,map_add,h,j,map_add,add_mul]

def reverseShift : MP →ₐ[ℚ] MP := bind₁ (fun i => X i-1)

def upper (N : ℕ) (m : Mon) := m.filter (fun i => N≤ofDual i)

lemma extra (hd : ∀ n, y N ∣ K n) (P : MP) : y N ∣ op K P := by
  rw [apply_op]
  exact Finset.dvd_sum (fun n _ => dvd_mul_of_dvd_right (hd n) _)

lemma insert_high (hl : ignores K N) {m : Mon}
    (h : ∀ c : ℚ, ∀ P : MP, mon (upper N m) * y N ∣ op K (reverseShift (monomial m c)*P))
    (i : ℕᵒᵈ) (c : ℚ) (P : MP) :
    mon (upper N (m+Finsupp.single i 1)) * y N ∣
      op K (reverseShift (monomial (m+Finsupp.single i 1) c)*P) := by
  have e : reverseShift (X i)=X i-1 := bind₁_X_right _ _
  rw [monomial_add_single,pow_one,map_mul reverseShift,e,upper,Finsupp.filter_add]
  by_cases hi : N≤ofDual i
  · rw [Finsupp.filter_single_of_pos (fun k : ℕᵒᵈ => N≤ofDual k) (a:=i) hi,mul_right_comm,high_factor K hl i hi]
    have eq (u : Mon) : mon (u+Finsupp.single i 1) = mon u * MvPowerSeries.X i := by
      rw [mon,mon,←pow_one (MvPowerSeries.X i : PS),MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial,one_mul]
    rw [eq,mul_right_comm]
    exact mul_dvd_mul (h c P) (dvd_refl _)
  · rw [Finsupp.filter_single_of_neg (fun k : ℕᵒᵈ => N≤ofDual k) (a:=i) hi,add_zero,mul_assoc]
    exact h c ((X i-1)*P)

theorem higher_divisor (hl : ignores K N) (hd : ∀ n, y N ∣ K n) (m : Mon) :
    ∀ c : ℚ, ∀ P : MP, mon (upper N m) * y N ∣ op K (reverseShift (monomial m c)*P) := by
  induction m using Finsupp.induction₂ with
  | zero =>
    intro c P
    simp only [upper,Finsupp.filter_zero,mon,MvPowerSeries.monomial_zero_eq_C,
      map_one,one_mul]
    exact extra K hd _
  | add_single i r m _ _ ih =>
    suffices step : ∀ k, ∀ c : ℚ, ∀ P : MP,
        mon (upper N (m+Finsupp.single i k)) * y N ∣
          op K (reverseShift (monomial (m+Finsupp.single i k) c)*P) from step r
    intro k
    induction k with
    | zero => simpa using ih
    | succ k hi =>
      rw [Finsupp.single_add,←add_assoc]
      exact insert_high K hl hi i

lemma strict {j h : ℕ} (m : Mon) (hn : h<N) :
    toLex (barrier j (h,m)) < toLex (upper N m + Finsupp.single (toDual N) 1) := by
  apply lex_lt N
  · intro i hi
    have lt := hn.trans hi
    rw [barrier_exp]
    simp only [lt,ite_true,ite_eq_right lt.ne,add_zero,expAt,upper,
      Finsupp.filter_apply,Finsupp.add_apply]
    rw [Finsupp.single_eq_of_ne (show toDual i ≠ toDual N from hi.ne'),add_zero,
        ite_eq_left (show N≤ofDual (toDual i) from hi.le)]
  · rw [barrier_exp]
    simp [expAt,upper,Finsupp.filter_apply,hn,hn.ne]

theorem changed {j h : ℕ} (hn : h<N) (hl : ignores K N) (hd : ∀ n, y N ∣ K n)
    (P : MP) {v : Mon} (hv : MvPowerSeries.coeff v (op K P) ≠ 0) :
    ∃ m ∈ (shift P).support, toLex (barrier j (h,m)) < toLex v := by
  have e : P = reverseShift (shift P) := (unshift P).symm
  rw [e,MvPolynomial.as_sum (shift P),map_sum,map_sum,map_sum] at hv
  obtain ⟨m,hm,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hh := higher_divisor K hl hd m ((shift P).coeff m) 1
  have div : mon (upper N m + Finsupp.single (toDual N) 1) ∣
      op K (reverseShift (monomial m ((shift P).coeff m))) := by
    rw [mul_one,mon,show y N = MvPowerSeries.monomial (Finsupp.single (toDual N) 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial,one_mul] at hh
    exact hh
  exact ⟨m,hm,(strict m hn).trans_le (forced div hv)⟩

end D7.Cutoff
