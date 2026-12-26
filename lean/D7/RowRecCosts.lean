import D7.RowRecIsolated

/-!
# Charging arbitrary subsets of the moving positions

The smaller profile pays its full multiplicities. On the larger side,
subtract h once at each moving size. Unchanged positions remain in the
sum whenever they are chosen.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def charge (M : Multiset ℕ) (h : ℕ) (G : Directions) (p : ℕ) :=
  M.count p - if p ∈ moving M G then h else 0

def thin (L M : Multiset ℕ) (h : ℕ) (F G : Directions) :=
  (moving (L+M) (F+G)).filter fun p => L.count p<h

variable {L M : Multiset ℕ} {F G : Directions} {h p : ℕ}

lemma charge_le (M : Multiset ℕ) (h : ℕ) (G : Directions) (p : ℕ) :
    M.count p-h ≤ charge M h G p := by
  unfold charge
  split <;> omega

lemma subset_cost (L : Multiset ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, L.count p ≤ L.card := by
  have h := Multiset.sum_count_eq_card (m:=L) (s:=S∪L.toFinset)
    (fun p hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp)))
  exact (Finset.sum_le_sum_of_subset Finset.subset_union_left).trans h.le

theorem Family.charges (e : Family L M h F G) (S : Finset ℕ) :
    (∑ p ∈ S, charge M h G p)+rho F G ≤ L.card := by
  let Y := moving M G
  let K := S∪M.toFinset
  have sub : Y ⊆ K := (moving_sub M G).trans Finset.subset_union_right
  have pos (p : ℕ) : (if p ∈ Y then h else 0) ≤ M.count p := by
    split
    · exact moving_cost (fun z => (e.valid z).right) ‹_›
    · exact Nat.zero_le _
  have eq : (∑ p ∈ K, charge M h G p)+h*Y.card = M.card := by
    have hm : ∑ p ∈ K, (if p ∈ Y then h else 0)=h*Y.card := by
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub,Finset.sum_const,smul_eq_mul,mul_comm]
    rw [←hm,←Finset.sum_add_distrib]
    have total := Multiset.sum_count_eq_card (m:=M) (s:=K)
      (fun p hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp)))
    apply Eq.trans _ total
    exact Finset.sum_congr rfl (fun p _ => Nat.sub_add_cancel (pos p))
  have le : ∑ p ∈ S, charge M h G p ≤ ∑ p ∈ K, charge M h G p :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  have hb : M.card-h*Y.card+rho F G ≤ L.card := e.degree_budget
  omega

lemma Family.thin_count (e : Family L M h F G) :
    L.card-h-(L.card-h)/h ≤ (thin L M h F G).card := by
  let S := moving (L+M) (F+G)
  let B := S.filter (fun p => ¬L.count p<h)
  have bound : B.card≤L.card/h := by
    apply (Nat.le_div_iff_mul_le e.sizes.pos).mpr
    have he : ∑ _p ∈ B, h ≤ ∑ p ∈ B, L.count p := by
      apply Finset.sum_le_sum
      exact fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2
    rw [Finset.sum_const,smul_eq_mul] at he
    exact he.trans (subset_cost L B)
  have hc : (thin L M h F G).card+B.card=S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (fun p => L.count p<h)
  have lower : L.card-h+rho F G ≤ S.card := e.position_budget
  have pos := e.rank_pos
  rw [Nat.div_eq_sub_div e.sizes.pos e.sizes.upper.le] at bound
  omega

variable {A B U V : Side}

lemma DifferentData.thin_size (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (hp : p∈thin (profile A) (profile B) h
      (differences A U h) (differences B V h)) : 2*h-2≤(profile B).count p := by
  obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hp
  have h₀ := short_group e.left o.lowA lt
  have onB := ((e.family o).moving_cases hm).resolve_left (group_off h₀)
  exact (isolated o.lower e.positiveB e.right o.lowB data.flip h₀ onB).2

theorem DifferentData.high_cost (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) :
    (h-2)*(A.card-h-(A.card-h)/h) ≤ h+(A.card-h)-1 := by
  let S := thin (profile A) (profile B) h (differences A U h) (differences B V h)
  let G := differences B V h
  have he : ∑ _p ∈ S, (h-2) ≤ ∑ p ∈ S, charge (profile B) h G p := by
    apply Finset.sum_le_sum
    intro p hp
    apply le_trans _ (charge_le _ _ _ _)
    have := e.thin_size o data hp
    omega
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at he
  have w := e.family o
  have hb := w.charges S
  have lower : A.card-h-(A.card-h)/h ≤ S.card := by
    simpa only [profile_card] using w.thin_count
  have pos := w.rank_pos
  rw [profile_card] at hb
  apply (Nat.mul_le_mul_left _ lower).trans
  apply he.trans
  have := o.upper
  unfold G at he ⊢
  omega

end D7.RowRec
