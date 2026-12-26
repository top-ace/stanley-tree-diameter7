import D7.RowRec

/-!
# Monic rows with their constant terms deleted

A zero in the row records a zero root. For a positive label the root is
its reciprocal. All statements keep multiplicities, even at zero.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def reciprocal (i : ℕ) : ℚ := (i : ℚ)⁻¹

def monicRow (c : Row) : Poly :=
  ((c.map reciprocal).map (fun a => X - C a)).prod

def N (c : Row) : Poly := monicRow c - C ((monicRow c).coeff 0)

def weight (c : Row) : ℚ := (c.map reciprocal).sum

lemma monicRow_monic (c : Row) : (monicRow c).Monic :=
  monic_multisetProd_X_sub_C _

lemma monicRow_degree (c : Row) : (monicRow c).natDegree = c.card := by
  rw [monicRow,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map]

lemma monicRow_roots (c : Row) : (monicRow c).roots = c.map reciprocal :=
  roots_multiset_prod_X_sub_C _

lemma monicRow_injective : Function.Injective monicRow := by
  intro c d h
  apply Multiset.map_injective (f:=reciprocal) (inv_injective.comp Nat.cast_injective)
  rw [←monicRow_roots,←monicRow_roots,h]

lemma monicRow_add (c d : Row) : monicRow (c+d) = monicRow c * monicRow d := by
  simp [monicRow]

lemma N_top (c : Row) {p : ℕ} (hp : 0<p) (hc : c.card=p) :
    (N c).coeff p = 1 := by
  have e := (monicRow_monic c).coeff_natDegree
  rw [monicRow_degree,hc] at e
  rw [N,coeff_sub,coeff_C,ite_eq_right hp.ne',sub_zero,e]

lemma N_difference {c d : Row} (h : N c = N d) :
    ∃ a : ℚ, monicRow c - monicRow d = C a := by
  refine ⟨(monicRow c).coeff 0 - (monicRow d).coeff 0,?_⟩
  rw [map_sub]
  unfold N at h
  linear_combination h

lemma row_root {c : Row} {i : ℕ} (hi : i ∈ c) :
    eval (reciprocal i) (monicRow c) = 0 := by
  rw [←IsRoot.def,←mem_roots (monicRow_monic c).ne_zero,monicRow_roots]
  exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩

theorem shared_root {c d : Row} {i : ℕ} (h : N c = N d) (hc : i ∈ c) (hd : i ∈ d) : c=d := by
  obtain ⟨a,ha⟩ := N_difference h
  have hz := congrArg (eval (reciprocal i)) ha
  rw [eval_sub,row_root hc,row_root hd,sub_self,eval_C] at hz
  rw [←hz,map_zero] at ha
  exact monicRow_injective (sub_eq_zero.mp ha)

lemma N_weight (c : Row) (hc : 2 ≤ c.card) :
    (N c).coeff (c.card-1) = -weight c := by
  have h := multiset_prod_X_sub_C_coeff_card_pred (c.map reciprocal)
    (by rw [Multiset.card_map]; omega)
  rw [Multiset.card_map] at h
  rw [N,coeff_sub,coeff_C,ite_eq_right (by omega : c.card-1≠0),sub_zero]
  exact h

theorem weight_eq {c d : Row} (h : N c = N d) (hc : 2 ≤ c.card) (hd : c.card=d.card) :
    weight c = weight d := by
  apply neg_injective
  rw [←N_weight c hc,←N_weight d (by omega),h,hd]

/-- Two monic products with matched positive-degree coefficients.
The leading term first forces the two shifts to sum to zero. -/
lemma pair_algebra {P Q R S : Poly} {p : ℕ} (hp : 0 < p)
    (hP : P.coeff p = 1) (hQ : Q.coeff p = 1)
    (h : P*Q=R*S) (h₁ : ∃ a, P-R=C a) (h₂ : ∃ b, Q-S=C b) :
    (P=R ∧ Q=S) ∨ (P=S ∧ Q=R) := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have he : C b*P + C a*Q = C (a*b) := by
    rw [map_mul]
    linear_combination h - Q*ha - R*hb + C b*ha
  have hab := congrArg (fun f : Poly => f.coeff p) he
  simp only [coeff_add,coeff_C_mul,hP,hQ,mul_one,coeff_C,ite_eq_right hp.ne'] at hab
  have hb' : b= -a := eq_neg_of_add_eq_zero_left hab
  rw [hb',map_neg] at hb he
  by_cases hz : a=0
  · rw [hz,map_zero] at ha hb
    rw [neg_zero] at hb
    exact Or.inl ⟨sub_eq_zero.mp ha,sub_eq_zero.mp hb⟩
  · rw [map_mul,map_neg] at he
    right
    have hs : P=S := by
      apply mul_left_cancel₀ (C_eq_zero.not.mpr hz)
      linear_combination -he + C a*hb
    exact ⟨hs,by linear_combination ha + hb - hs⟩

lemma two_matched {c d r s : Row} (hc : 0<c.card) (hd : c.card=d.card)
    (roots : c+d=r+s) (h₁ : N c=N r) (h₂ : N d=N s) :
    (c=r ∧ d=s) ∨ (c=s ∧ d=r) := by
  have H := congrArg monicRow roots
  rw [monicRow_add,monicRow_add] at H
  have hP := (monicRow_monic c).coeff_natDegree
  have hQ := (monicRow_monic d).coeff_natDegree
  rw [monicRow_degree] at hP
  rw [monicRow_degree,←hd] at hQ
  simpa only [monicRow_injective.eq_iff] using
    pair_algebra hc hP hQ H (N_difference h₁) (N_difference h₂)

theorem two_rows {c d r s : Row} (hc : 0<c.card) (hd : c.card=d.card)
    (roots : c+d=r+s) (rows : ({N c,N d} : Multiset Poly) = {N r,N s}) :
    ({c,d} : Side) = {r,s} := by
  have choose : (N c=N r ∧ N d=N s) ∨ (N c=N s ∧ N d=N r) := by
    have hm : N c ∈ ({N r,N s} : Multiset Poly) := by rw [←rows]; simp
    rcases (show N c=N r ∨ N c=N s by simpa using hm) with h|h
    · rw [h] at rows
      exact Or.inl ⟨h,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp rows)⟩
    · rw [h,show ({N r,N s} : Multiset Poly) = {N s,N r} from Multiset.cons_swap _ _ 0] at rows
      exact Or.inr ⟨h,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp rows)⟩
  rcases choose with ⟨h,k⟩ | ⟨h,k⟩
  · rcases two_matched hc hd roots h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Multiset.cons_swap _ _ 0
  · rw [add_comm r s] at roots
    rcases two_matched hc hd roots h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Multiset.cons_swap _ _ 0
    · rfl

end D7.RowRec
