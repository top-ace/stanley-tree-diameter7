import D7.RowRecInitial

/-!
# Orders three and four

Sum the two local cost estimates over the actual initial positions.
The two arithmetic inequalities feed the existing length test. The
resulting bound m<2h forces a unique moving size on the shorter side.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def occupied (P : Finset ℕ) (a : ℕ → ℕ) (h : ℕ) := P.filter (fun p => h<a p)

lemma sum_budget (P : Finset ℕ) (a b t : ℕ → ℕ) (h m r : ℕ)
    (ha : ∑ p ∈ P, a p ≤ m) (hb : (∑ p ∈ P, b p)+r≤m)
    (localPrice : ∀ p ∈ P, (a p≤h → 2≤b p+t p) ∧ (h<a p → h+2≤a p+b p+t p)) :
    let j := (occupied P a h).card
    2*P.card+h*j+r≤2*m+∑ p ∈ P, t p ∧ 2*(P.card-j)+r≤m+∑ p ∈ P, t p := by
  have both : ∑ p ∈ P, (2 + if h<a p then h else 0) ≤
      ∑ p ∈ P, (a p+b p+t p) := by
    apply Finset.sum_le_sum
    intro p hp
    have := localPrice p hp
    split <;> omega
  have other : ∑ p ∈ P, (if h<a p then 0 else 2) ≤ ∑ p ∈ P, (b p+t p) := by
    apply Finset.sum_le_sum
    intro p hp
    have := localPrice p hp
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_filter,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_comm _ 2,mul_comm _ h,Finset.sum_add_distrib,
    Finset.sum_add_distrib] at both
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,smul_zero,zero_add,smul_eq_mul,
    Finset.sum_add_distrib] at other
  have hc := Finset.card_filter_add_card_filter_not (s:=P) (fun p => h<a p)
  unfold occupied
  dsimp only
  omega

variable {L M : Multiset ℕ} {F G : Directions} {A B U V : Side} {h : ℕ}

lemma Family.unique_short (e : Family L M h F G) (cap : L.card<2*h) :
    ∃ p, moving L F={p} := by
  obtain ⟨p,hp⟩ := e.moving_left
  have hp' := moving_cost (fun z => (e.valid z).left) hp
  refine ⟨p,Finset.ext (fun q => ?_)⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hq
    have hq' := moving_cost (fun z => (e.valid z).left) hq
    by_contra ne
    have := pair_count_upper L ne
    omega
  · rintro rfl
    exact hp

theorem DifferentData.orders_three_four (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (ord : h=3 ∨ h=4) :
    A.card≤2*h-1 ∧ (∃ p, moving (profile A) (differences A U h)={p}) ∧
      rho (differences A U h) (differences B V h)=1 := by
  let F := differences A U h
  let G := differences B V h
  let a := fun p => (profile A).count p
  obtain ⟨P,sub,card,init⟩ := e.initial_set o
  have w := e.family o
  have price (p : ℕ) (hp : p ∈ P) :
      (a p≤h → 2≤largerCost B V h p+0) ∧
      (h<a p → h+2≤a p+largerCost B V h p+0) := by
    simpa only [Nat.add_zero] using e.initial_price o data ord (sub hp) (init p hp)
  have bound := sum_budget P a (largerCost B V h) (fun _ => 0) h A.card (rho F G)
    (by simpa only [profile_card] using subset_cost (profile A) P)
    (by simpa only [profile_card,largerCost,F,G] using w.charges P) price
  dsimp only at bound
  rw [card,Finset.sum_const_zero,add_zero,add_zero] at bound
  have subJ : (occupied P a h).card ≤ A.card-h+1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans card.le
  have lim := (D7.Bounds.orders_three_four ord o.upper w.rank_pos subJ bound.1 bound.2).2.1
  obtain ⟨p,hp⟩ := w.unique_short (by rw [profile_card]; omega)
  exact ⟨lim,⟨p,hp⟩,w.one_active hp⟩

end D7.RowRec
