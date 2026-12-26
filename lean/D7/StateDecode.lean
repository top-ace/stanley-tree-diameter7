import D7.StateCancel

/-!
# Decoding the projected type product

Choose a radix larger than every first coordinate and specialize
y = T, z = T^radix. Among products of 1 - T^k for positive k, the
least possible k has coefficient minus its multiplicity. Cancellation
then recovers all exponents, including repeated ones.
-/

noncomputable section
namespace D7.State
open Polynomial

def univariate (s : Multiset ℕ) : Polynomial ℚ :=
  (s.map fun k => 1 - X^k).prod

lemma univariate_cons (k : ℕ) (s : Multiset ℕ) :
    univariate (k ::ₘ s) = (1-X^k) * univariate s := by
  rw [univariate,Multiset.map_cons,Multiset.prod_cons]
  rfl

lemma lowest {k : ℕ} (hk : 0 < k) {s : Multiset ℕ} (hs : ∀ i ∈ s, k ≤ i) :
    (univariate s).coeff 0 = 1 ∧ (univariate s).coeff k = -(s.count k : ℚ) := by
  induction s using Multiset.induction_on with
  | empty => simp [univariate,coeff_one,hk.ne']
  | cons i s ih =>
    obtain ⟨a,b⟩ := ih (fun j hj => hs _ (Multiset.mem_cons_of_mem hj))
    have h := hs i (Multiset.mem_cons_self _ _)
    have hi := (lt_of_lt_of_le hk h).not_ge
    rw [univariate_cons,sub_mul,one_mul,coeff_sub,coeff_sub,coeff_X_pow_mul',
      coeff_X_pow_mul',a,b,ite_eq_right hi,sub_zero,Multiset.count_cons]
    refine ⟨rfl,?_⟩
    rcases h.eq_or_lt with rfl|hlt
    · simp [a]; ring
    simp [hlt.ne,hlt.not_ge]

lemma unit_factor {k : ℕ} (hk : 0 < k) : (1-X^k : Polynomial ℚ) ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp [hk.ne'] at e

theorem univariate_injective {s t : Multiset ℕ}
    (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, 0 < i)
    (he : univariate s = univariate t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases h : s + t = 0
    · have hc := congrArg Multiset.card h
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨k,hk,hl⟩ := Multiset.exists_min_image id h
    change ∀ i ∈ s + t, k ≤ i at hl
    have hp : 0 < k := (Multiset.mem_add.mp hk).elim (hs k) (ht k)
    have a := (lowest hp (s:=s) (fun i hi => hl i (Multiset.mem_add.mpr (.inl hi)))).2
    have b := (lowest hp (s:=t) (fun i hi => hl i (Multiset.mem_add.mpr (.inr hi)))).2
    rw [he,b,neg_inj,Nat.cast_inj] at a
    have hh : k ∈ s ∧ k ∈ t := by
      rw [←Multiset.count_pos,←Multiset.count_pos,a,and_self]
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,a,or_self] at hk
      exact hk
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hh.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem hh.2
    rw [univariate_cons,univariate_cons] at he
    exact congrArg (k ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi))
      (mul_left_cancel₀ (unit_factor hp) he))

def pack (m : ℕ) (p : ℕ × ℕ) := p.1 + m*p.2
def unpack (m k : ℕ) := (k % m, k / m)

lemma unpack_map {m : ℕ} {s : Multiset (ℕ × ℕ)} (h : ∀ p ∈ s, p.1 < m) :
    (s.map (pack m)).map (unpack m) = s := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl (g:=id) ?_).trans (Multiset.map_id _)
  intro p hp
  have e := h p hp
  simp [pack,unpack,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _
    _ (Nat.zero_lt_of_lt e),Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]

lemma factors_pack (m : ℕ) (s : Multiset (ℕ × ℕ)) :
    factors (X : Polynomial ℚ) (X^m) s = univariate (s.map (pack m)) := by
  simp only [factors,univariate,Multiset.map_map,Function.comp_def,pack,pow_add,pow_mul]

lemma packed_pos {m : ℕ} (hm : 0 < m) {s : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, 0 < p.1+p.2) : ∀ k ∈ s.map (pack m), 0 < k := by
  intro k hk
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hk
  have h := hs p hp
  unfold pack
  rcases Nat.eq_zero_or_pos p.2 with hq|hq
  · omega
  exact Nat.add_pos_right _ (Nat.mul_pos hm hq)

theorem factors_injective {s t : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, 0 < p.1+p.2) (ht : ∀ p ∈ t, 0 < p.1+p.2)
    (he : ∀ m : ℕ, factors (X : Polynomial ℚ) (X^m) s = factors X (X^m) t) : s = t := by
  let m := ((s+t).map Prod.fst).sum + 1
  have hm : 0 < m := Nat.succ_pos _
  have bound (p : ℕ × ℕ) (hp : p ∈ s+t) : p.1 < m :=
    Nat.lt_succ_of_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) p.1
      (Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  have e := he m
  rw [factors_pack,factors_pack] at e
  have e' := univariate_injective (packed_pos hm hs) (packed_pos hm ht) e
  have a := unpack_map (s:=s) (fun p hp => bound p (Multiset.mem_add.mpr (.inl hp)))
  have b := unpack_map (s:=t) (fun p hp => bound p (Multiset.mem_add.mpr (.inr hp)))
  rw [←a,←b,e']

end D7.State

