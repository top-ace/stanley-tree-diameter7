import D7.StateCrest

/-!
# Irreducibility and recovery of a terminal row from its crest

A monic linear lift would have the form T+(1+D)^k, since its
constant divides D(1+D)^s and has value one at zero. Substitution
and the linear coefficient in D force k=0. The value T=-1 is
excluded because every terminal label is positive.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def validRow (c : Row) := 0 < c.card ∧ ∀ i ∈ c, 0 < i

lemma valid_zero {s : Side} {c : Row} (hc : c ∈ zeroRows s) : validRow c := by
  refine ⟨zero_size hc,?_⟩
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  exact row_pos b

lemma unit_at_origin {p : Uni} (hu : IsUnit p) (he : eval 0 p = 1) : p=1 := by
  obtain ⟨a,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
  rw [eval_C] at he
  rw [he,map_one]

lemma divisor_power {s : ℕ} {p : Uni} (he : eval 0 p = 1)
    (hd : p ∣ X * (1+X)^s) : ∃ k : ℕ, p = (1+X)^k := by
  have cop : IsCoprime p X := by
    apply IsCoprime.symm
    rw [prime_X.coprime_iff_not_dvd,X_dvd_iff,coeff_zero_eq_eval_zero,he]
    exact one_ne_zero
  have prime : Prime (1+X : Uni) := by
    simpa [sub_eq_add_neg,add_comm] using prime_X_sub_C (-1:ℚ)
  obtain ⟨k,_,ha⟩ := (dvd_prime_pow prime s).mp (cop.dvd_of_dvd_mul_left hd)
  obtain ⟨u,hu⟩ := ha.symm
  have hv := congrArg (eval 0) hu
  rw [eval_mul,eval_pow,eval_add,eval_X,eval_one,add_zero,one_pow,one_mul,he] at hv
  refine ⟨k,?_⟩
  rw [←hu,unit_at_origin u.isUnit hv,mul_one]

lemma powers_at_origin {c : Row} (hc : 0 < c.card) (k : ℕ) :
    eval 0 (eval (-(1+X)^k) (RowRec.product (powers c))) = 0 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp hc)
  obtain ⟨d,rfl⟩ := Multiset.exists_cons_of_mem hi
  rw [powers_eval,Multiset.map_cons,Multiset.prod_cons,eval_mul]
  simp [eval_pow]

lemma lift_excluded {c : Row} (hc : validRow c) (k : ℕ) :
    eval (-(1+X)^k) (crest c) ≠ 0 := by
  intro h
  rw [crest,eval_add,eval_mul,eval_mul,eval_C,eval_X_pow,eval_add,eval_X,eval_one] at h
  have f := congrArg (fun p : Uni => p.coeff 1) h
  change (_ + _ : Uni).coeff 1 = (0:Uni).coeff 1 at f
  rw [coeff_add,linear_product,coeff_X_mul _ 0,coeff_zero,
    coeff_zero_eq_eval_zero (eval _ _),powers_at_origin hc.1] at f
  simp only [eval_add,eval_neg,eval_pow,eval_X,eval_one,add_zero,one_pow,neg_add_cancel,
    mul_zero,coeff_add,coeff_neg,coeff_one_add_X_pow,Nat.choose_one_right,coeff_one,
    ite_eq_right one_ne_zero] at f
  have hk : k=0 := by simpa using f
  subst k
  simp only [pow_zero,neg_add_cancel,mul_zero,zero_add] at h
  have he := (mul_eq_zero.mp h).resolve_left X_ne_zero
  rw [powers_eval] at he
  obtain ⟨i,hi,hh⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
  have e := congrArg (fun p : Uni => p.coeff 1) hh
  have hn := (hc.2 i hi).ne'
  simp [coeff_one_add_X_pow,coeff_one,hn] at e

lemma proper_lift {c : Row} (hc : validRow c) {f : Bi} (hm : f.Monic)
    (hd : f ∣ crest c) (hu : eval 0 (f.coeff 0) ≠ 0) : f.natDegree = 0 := by
  by_contra hn
  obtain ⟨h,e⟩ := candidate_linear hm hd hu hn
  have d : f.coeff 0 ∣ X * (1+X)^c.sum := by
    rw [←crest_zero hc.1,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    exact (_root_.map_dvd (evalRingHom 0) hd)
  obtain ⟨k,hk⟩ := divisor_power e d
  apply lift_excluded hc k
  obtain ⟨g,he⟩ := hd
  rw [he,eval_mul,h,hk,eval_add,eval_X,eval_C,neg_add_cancel,zero_mul]

theorem crest_irreducible {c : Row} (hc : validRow c) : Irreducible (crest c) := by
  obtain ⟨hm,hd⟩ := crest_monic c
  rw [hm.irreducible_iff_natDegree]
  refine ⟨?_,fun f g hf hg he => ?_⟩
  · intro h
    rw [h,natDegree_one] at hd
    omega
  rcases simple_constant hc.1 he with h|h
  · exact .inl (proper_lift hc hf ⟨g,he.symm⟩ h)
  exact .inr (proper_lift hc hg ⟨f,he.symm.trans (mul_comm _ _)⟩ h)

theorem crest_injective : Function.Injective crest := by
  intro c d h
  have e := congrArg Polynomial.natDegree h
  rw [(crest_monic c).2,(crest_monic d).2] at e
  rw [crest,crest,Nat.succ.inj e] at h
  have hp := RowRec.product_injective (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero)
    (add_left_cancel h))
  apply Multiset.map_injective (f:=fun i => (1+X : Uni)^i) _ hp
  intro i j he
  have hh := congrArg (fun p : Uni => p.coeff 1) he
  simpa [coeff_one_add_X_pow] using hh

end D7.State

