import D7.StatePairProbe

/-!
# From the weighted edge sum to the endpoint-degree multiset

All denominators of the rescaled terms are regular at zero. Equality
on the positive rationals therefore gives equality at zero by ordinary
polynomial identity, without any limiting argument.
-/

noncomputable section
namespace D7.State
open Polynomial

def regularAtZero (f : ℚ → ℚ) : Prop :=
  ∃ P Q : ℚ[X], eval 0 Q ≠ 0 ∧ ∀ t : ℚ, 0 ≤ t → eval t P = f t * eval t Q

lemma sum_regular (p : Ends) (s : EdgeList) : regularAtZero (sumAt p s) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp [sumAt]⟩
  | cons q s ih =>
    obtain ⟨P,Q,hQ,h⟩ := ih
    let c := p.1
    let D (i : ℕ) : ℚ[X] := X^(c-i) + X^(i-c)
    let R := D q.1 * D q.2
    let j := orderAt p.1 q - (p.2-p.1)
    have e (t : ℚ) : eval t R = bottomAt p.1 q.1 t * bottomAt p.1 q.2 t := by
      simp [R,D,c,bottomAt,eval_mul,eval_pow]
    have hr (t : ℚ) (ht : 0 ≤ t) : eval t R ≠ 0 := by
      rw [e]
      exact mul_ne_zero (bottom_pos _ _ ht).ne' (bottom_pos _ _ ht).ne'
    refine ⟨X^j * Q + P * R, Q * R, ?_, ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero hQ (hr 0 le_rfl)
    intro t ht
    have add : sumAt p (q ::ₘ s) t = termAt p q t + sumAt p s t := by simp [sumAt]
    rw [eval_add,eval_mul,eval_mul (p:=P) (q:=R),eval_mul (p:=Q) (q:=R),
      eval_pow,eval_X,h t ht,add,termAt,←e]
    change t^j * eval t Q + _ = (t^j / eval t R + _) * _
    have hn := hr t ht
    field_simp

lemma regular_extend {f g : ℚ → ℚ} (hf : regularAtZero f) (hg : regularAtZero g)
    (he : ∀ t, 0 < t → f t = g t) : f 0 = g 0 := by
  obtain ⟨P,Q,hQ,h⟩ := hf
  obtain ⟨U,V,hV,k⟩ := hg
  have e : P * V = U * Q := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro t ht
    change 0 < t at ht
    change eval t _ = eval t _
    rw [eval_mul,eval_mul,h t ht.le,k t ht.le,he t ht]
    ring
  have hz := congrArg (eval 0) e
  rw [eval_mul,eval_mul,h 0 le_rfl,k 0 le_rfl,mul_assoc,mul_assoc,mul_comm (eval 0 V)] at hz
  exact mul_right_cancel₀ (mul_ne_zero hQ hV) hz

def ordered (s : EdgeList) : Prop := ∀ p ∈ s, p.1 ≤ p.2

lemma first_count {p : Ends} {s t : EdgeList} (hp : p.1 ≤ p.2)
    (hs : ∀ q ∈ s, before p q) (ht : ∀ q ∈ t, before p q)
    (h : ∀ x y : ℚ, 0 < x → 0 < y → edgeSum x y s = edgeSum x y t) :
    s.count p = t.count p := by
  have e : sumAt p s 0 = sumAt p t 0 := by
    refine regular_extend (sum_regular _ _) (sum_regular _ _) ?_
    intro a ha
    have hv := h (a^p.1)⁻¹ a (by positivity) ha
    rw [scaled_sum hp hs ha,scaled_sum hp ht ha] at hv
    exact mul_left_cancel₀ (pow_pos ha _).ne' hv
  rw [constant_sum hp hs,constant_sum hp ht] at e
  exact Nat.cast_injective (mul_right_cancel₀ (constant_pair _) e)

theorem edgeSum_injective {s t : EdgeList} (hs : ordered s) (ht : ordered t)
    (h : ∀ x y : ℚ, 0 < x → 0 < y → edgeSum x y s = edgeSum x y t) : s = t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t = 0
    · have hc := congrArg Multiset.card hn
      rw [Multiset.card_add,Multiset.card_zero] at hc
      rw [Multiset.card_eq_zero.mp (show s.card = 0 by omega),
        Multiset.card_eq_zero.mp (show t.card = 0 by omega)]
    obtain ⟨p,hp,hl⟩ := first_pair hn
    have he := first_count (s:=s) (t:=t) (p:=p) ((Multiset.mem_add.mp hp).elim (hs p) (ht p))
      (fun q hq => hl q (Multiset.mem_add.mpr (.inl hq)))
      (fun q hq => hl q (Multiset.mem_add.mpr (.inr hq))) h
    have both : p ∈ s ∧ p ∈ t := by
      rw [←Multiset.count_pos,←Multiset.count_pos,he,and_self]
      rw [Multiset.mem_add,←Multiset.count_pos,←Multiset.count_pos,he,or_self] at hp
      exact hp
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem both.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem both.2
    refine congrArg (p ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _)
      (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      (fun i hi => ht i (Multiset.mem_cons_of_mem hi)) ?_)
    intro x y hx hy
    have he' := h x y hx hy
    simp only [edgeSum,Multiset.map_cons,Multiset.sum_cons,add_right_inj] at he'
    exact he'

end D7.State

