import D7.RowRecTriLimits

/-!
# Second order and the exceptional saving at triples

A residual triple saves one unit. At length five the other three initial
positions already use all available charged copies and savings on the
larger side. Three copies at the occupied smaller position cannot suffice.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def saving (A B : Side) (p : ℕ) := if tripleAt A B p then 1 else 0

variable {A B U V : Side} {p : ℕ}

lemma DifferentData.second_price (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V 2)
    (atP : initial (totalSizes A B U V 2) (A.card-2) p) :
    let a := (profile A).count p
    let b := largerCost B V 2 p
    let t := saving A B p
    (a≤2 → 2≤b+t) ∧ (2<a → 2+2≤a+b+t) ∧ (a=3 → 1≤b+t) := by
  have lim := (e.opposite_min o data mem atP).1
  change (profile A).count p≤2 → 3≤(profile B).count p at lim
  have le : (profile B).count p-2 ≤ largerCost B V 2 p := charge_le _ _ _ _
  dsimp only
  unfold saving tripleAt
  split <;> omega

lemma DifferentData.second_cost (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) :
    A.card≤5 ∧ (4≤A.card → ∃ p, A.card-1≤(profile A).count p) := by
  let F := differences A U 2
  let G := differences B V 2
  let a := fun p => (profile A).count p
  let b := largerCost B V 2
  let t := saving A B
  obtain ⟨P,sub,card,init⟩ := e.initial_set o
  have hm := o.upper
  have len : P.card=A.card-1 := by omega
  have w := e.family o
  have prices (p : ℕ) (hp : p∈P) :
      (a p≤2 → 2≤b p+t p) ∧ (2<a p → 2+2≤a p+b p+t p) ∧ (a p=3 → 1≤b p+t p) :=
    e.second_price o data (sub hp) (init p hp)
  have ht : ∑ p ∈ P, t p ≤ rho F G + 1 := by
    have hh := e.initial_triples o data (P.filter (tripleAt A B))
      ((Finset.filter_subset _ _).trans sub)
      (fun p hp => init p (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
    simpa only [t,saving,Finset.sum_boole,Nat.cast_id,F,G] using hh
  have hB : (∑ p ∈ P, b p)+rho F G ≤ A.card := by
    simpa only [profile_card,b,largerCost,F,G] using w.charges P
  have all := sum_budget P a b t 2 A.card (rho F G)
    (by simpa only [a,profile_card] using subset_cost (profile A) P) hB
    (fun p hp => ⟨(prices p hp).1,(prices p hp).2.1⟩)
  dsimp only at all
  rw [len] at all
  let J := occupied P a 2
  have subJ : J.card≤A.card-1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans len.le
  have bound := D7.Bounds.order_two hm subJ ht all.1 all.2
  refine ⟨bound.2.1,?_⟩
  intro h₄
  have jpos : 0<J.card := by
    by_contra! bad
    have := bound.2.2.1 (Nat.eq_zero_of_le_zero bad)
    omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp jpos
  have occ : 2<a p := (Finset.mem_filter.mp hp).2
  refine ⟨p,?_⟩
  change A.card-1≤a p
  by_contra! small
  have m5 : A.card=5 := by omega
  have hp3 : a p=3 := by omega
  have hs : ∑ q ∈ P, (if 2<a q then 1 else 2) ≤ ∑ q ∈ P, (b q+t q) := by
    apply Finset.sum_le_sum
    intro q hq
    split
    · have he : q=p := by
        have hqm : q∈J := Finset.mem_filter.mpr ⟨hq,‹_›⟩
        have hlen : J.card=1 := by omega
        obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hlen
        rw [hx,Finset.mem_singleton] at hp hqm
        exact hqm.trans hp.symm
      exact (prices q hq).2.2 (he.symm ▸ hp3)
    · exact (prices q hq).1 (by omega)
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,Finset.sum_add_distrib] at hs
  have hc := Finset.card_filter_add_card_filter_not (s:=P) (fun q => 2<a q)
  unfold J occupied at bound jpos
  omega

theorem DifferentData.order_two (e : DifferentData A B U V) (o : ChangeOrder A B U V 2)
    (data : Weak (A+B) (U+V)) :
    A.card≤5 ∧ (∃ p, moving (profile A) (differences A U 2)={p} ∧
      A.card-1≤(profile A).count p) ∧ rho (differences A U 2) (differences B V 2)=1 := by
  obtain ⟨bound,large⟩ := e.second_cost o data
  have w := e.family o
  obtain ⟨p,hp⟩ := w.moving_left
  have lower := moving_cost (fun z => (w.valid z).left) hp
  have need : A.card-1≤(profile A).count p := by
    by_cases h : 4≤A.card
    · obtain ⟨q,hq⟩ := large h
      by_cases eq : p=q
      · rwa [eq]
      have he := pair_count_upper (profile A) eq
      rw [profile_card] at he
      omega
    · omega
  have he : moving (profile A) (differences A U 2)={p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hq' := moving_cost (fun z => (w.valid z).left) hq
      by_contra ne
      have hd := pair_count_upper (profile A) ne
      rw [profile_card] at hd
      omega
    · rintro rfl; exact hp
  exact ⟨bound,⟨p,he,need⟩,w.one_active he⟩

end D7.RowRec
