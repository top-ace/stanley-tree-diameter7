import D7.RowRecCount

/-!
# Local cancellation at a size of multiplicity strictly below j+l

Factor out the common power of the linear form. At the root, the
combined coefficient cancels the diagonal product. The next-order
divisibility detects a spare copy without a Laurent expansion.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l k p : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma local_column (hp : p ∈ L) (hk : k≤L.count p) (f : ℕ → ℚ) :
    ∃ R : Poly, column L k f =
      lin p^(L.count p-k)*(C (f p)*base (others L p)+lin p^k*R) := by
  obtain ⟨R,hR⟩ := remainder_dvd k f hp
  refine ⟨R,?_⟩
  rw [kernel] at hR
  rw [mul_add,←mul_assoc _ (lin p^k),←pow_add,Nat.sub_add_cancel hk]
  linear_combination hR

lemma double_other (L : Multiset ℕ) (p : ℕ) :
    base (others (L+L) p) = base (others L p)^2 := by
  rw [others,Multiset.filter_add,base_add,sq]; rfl

lemma Obstruction.local_form (e : Obstruction L j l f g c T)
    (hl : l≤L.count p) (lt : L.count p<j+l) :
    ∃ R : Poly, lin p^(j+l-L.count p)*(base (others L p)*T) =
      C (c p+f p*g p)*base (others L p)^2 + lin p^j*R := by
  have hj := e.start
  have le := e.order
  have hp := Multiset.count_pos.mp (hj.trans_le (le.trans hl))
  obtain ⟨F,hF⟩ := local_column hp (le.trans hl) f
  obtain ⟨G,hG⟩ := local_column hp hl g
  obtain ⟨W,hW⟩ := local_column (k:=j+l) (Multiset.mem_add.mpr (Or.inl hp : p ∈ L ∨ p ∈ L))
    (by rw [Multiset.count_add]; omega) c
  rw [Multiset.count_add,double_other] at hW
  let B := base (others L p)
  refine ⟨lin p^l*W + C (f p)*B*lin p^(l-j)*G + C (g p)*B*F + lin p^l*F*G,?_⟩
  let r := L.count p+L.count p-(j+l)
  apply mul_left_cancel₀ (pow_ne_zero r (show lin p≠0 from X_add_C_ne_zero _))
  rw [←mul_assoc,←pow_add,show r+(j+l-L.count p)=L.count p by unfold r; omega,
    ←mul_assoc,←base_split,e.total,hW,hF,hG]
  rw [show L.count p+L.count p-(j+l)=r by rfl, mul_mul_mul_comm (lin p ^ (L.count p-j)),
    ←pow_add,show L.count p-j+(L.count p-l)=r by unfold r; omega,←mul_add]
  congr 1
  rw [map_add,map_mul,pow_add]
  unfold B
  rw [show lin p^l=lin p^j*lin p^(l-j) by rw [←pow_add,Nat.add_sub_of_le le]]
  ring

theorem Obstruction.cancel (e : Obstruction L j l f g c T) (lt : L.count p<j+l) :
    c p+f p*g p=0 := by
  rcases lt_or_ge (L.count p) l with h|h
  · rw [short_total e.total e.both lt (Or.inr (e.right _ h)),e.right _ h,mul_zero,zero_add]
  obtain ⟨R,hR⟩ := e.local_form h lt
  have he := congrArg (eval (-(p:ℚ))) hR
  simp only [eval_mul,eval_add,eval_C,eval_pow,lin_zero,zero_pow e.start.ne',
    zero_pow (by omega : j+l-L.count p≠0),zero_mul,add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ (others_nonzero _ _))

lemma Obstruction.spare_zero (e : Obstruction L j l f g c T)
    (hl : l<L.count p) (lt : L.count p<j+l) :
    eval (-(p:ℚ)) T=0 := by
  obtain ⟨R,hR⟩ := e.local_form hl.le lt
  rw [e.cancel lt,map_zero,zero_mul,zero_add] at hR
  have d : lin p ∣ base (others L p)*T := by
    have h := dvd_trans (pow_dvd_pow (lin p)
      (show j+l-L.count p+1≤j by omega)) (dvd_mul_right (lin p^j) R)
    rw [←hR,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _
      (show lin p≠0 from X_add_C_ne_zero _))] at h
    exact h
  have he := at_root d
  rw [eval_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (others_nonzero _ _)

end D7.RowRec
