import D7.StateArcWitness

/-!
# Isolating two different changed rows

The two short positive packets identify the two centre records.
A discrepancy on each of two distinct row ratios orients both
trees by those ratios. The remaining uncertainty is an exchange
of the centre records relative to that orientation.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

variable {s t u w : Side} {p q : Tag} {c d : Row}

def SameHead (s u : Side) := effective s = effective u ∧ direct s = direct u
def Avoids (c : Row) (s : Side) :=
  ∀ p ∈ positive s, p.2.card • c ≠ c.card • p.2

lemma active_rate (h : positive s ≠ 0) : 0 < effective s :=
  Nat.add_pos_right _ (Multiset.card_pos.mpr h)

lemma Window.active (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    positive u ≠ 0 ∧ positive w ≠ 0 := by
  have e := congrArg Multiset.card (active_packets m.compare m.lit m.es m.et)
  by_cases hu : positive u=0 <;> by_cases hw : positive w=0 <;>
    simp [activePacket,hs,ht,hu,hw] at e ⊢

lemma Window.heads (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    SameHead s u ∧ SameHead t w ∨ SameHead s w ∧ SameHead t u := by
  obtain ⟨hu,hw⟩ := m.active hs ht
  have e := active_packets m.compare m.lit m.es m.et
  simp only [activePacket,ite_eq_right hs,ite_eq_right ht,ite_eq_right hu,ite_eq_right hw,
    Multiset.singleton_add] at e
  have k : (effective s,direct s) ∈ ((effective u,direct u) ::ₘ {(effective w,direct w)} :
      Multiset Tag) := by rw [←e]; simp
  simp only [Multiset.mem_cons,Multiset.mem_singleton] at k
  rcases k with a|a
  · rw [a] at e
    have b := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp e)
    exact .inl ⟨Prod.mk.inj a,Prod.mk.inj b⟩
  rw [a,show (effective u,direct u) ::ₘ ({(effective w,direct w)} : Multiset Tag) = (effective w,direct w) ::ₘ {(effective u,direct u)} from Multiset.cons_swap _ _ 0] at e
  have b := Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp e)
  exact .inr ⟨Prod.mk.inj a,Prod.mk.inj b⟩

lemma Window.turn (m : Window s t u w) : Window t s w u :=
  ⟨Zero.exchange_right (Zero.exchange_left m.compare),⟨m.lit.2,m.lit.1⟩,m.et,m.es⟩

lemma Changes.turn (e : Changes s t u w p) : Changes t s w u p := by
  unfold Changes at *
  rw [add_comm (positive t),add_comm (positive w)]
  exact e

lemma Covers.avoids (h : Covers c s) (n : c.card=d.card) (e : c ≠ d) : Avoids d s := by
  intro p hp he
  apply e
  apply row_cancel (positive_size hp)
  rw [h p hp,he,n]

lemma Avoids.no_hit {K : Type} [Field K] {r : Arc K}
    (a : Avoids c s) (h : r.Generic) (e : r.hit c) {p : Tag} (hp : p ∈ positive s) :
    ¬r.hit p.2 := fun k => a p hp (h.ratio e k)

lemma Avoids.not_whole {K : Type} [Field K] {r : Arc K}
    (a : Avoids c s) (h : r.Generic) (e : r.hit c) (hs : positive s ≠ 0) :
    ¬r.whole s := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hs
  exact fun k => a.no_hit h e hp (k _ hp)

structure Split (p : Tag) (s t u w : Side) : Prop where
  win : Window s t u w
  change : Changes s t u w p
  hs : positive s ≠ 0
  ht : positive t ≠ 0
  away : Avoids p.2 t
  away' : Avoids p.2 w

lemma Split.inverse (m : Split p s t u w) : Split p u w s t :=
  ⟨m.win.inverse,m.change.symm,(m.win.active m.hs m.ht).1,(m.win.active m.hs m.ht).2,
    m.away',m.away⟩

lemma Split.whole {K : Type} [Field K] [CharZero K] {r : Arc K} (m : Split p s t u w)
    (h : r.Generic) (e : r.hit p.2) : r.whole s :=
  (m.win.whole m.change h e).resolve_right (m.away.not_whole h e m.ht)

lemma Split.cover (m : Split p s t u w) : Covers p.2 s := by
  obtain ⟨r,h,a⟩ := moving_root m.change.valid
  exact fun j hj => h.ratio a (m.whole h a j hj)

lemma Split.no_mem (m : Split p s t u w) : p ∉ positive t :=
  fun hp => m.away p hp rfl

lemma Split.ne (m : Split p s t u w) : positive s ≠ positive u := by
  intro e
  apply m.change
  rw [Multiset.count_add,Multiset.count_add,e,Multiset.count_eq_zero.mpr m.no_mem,
    Multiset.count_eq_zero.mpr m.inverse.no_mem]

lemma Split.rows (m : Split p s t u w) : unpadded s = unpadded u ∧ unpadded t = unpadded w := by
  obtain ⟨r,h,e⟩ := moving_root m.change.valid
  have aux {a b c d : Side} (k : Split p a b c d) :
      (unpadded a+unpadded b).filter r.hit = unpadded a := by
    have hit := Multiset.filter_eq_self.mpr ((r.whole_rows _).mp (k.whole h e))
    have miss : (unpadded b).filter r.hit = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro j hj
      obtain ⟨hm,g⟩ := Multiset.mem_filter.mp hj
      obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hm
      exact k.away.no_hit h e hq g
    rw [Multiset.filter_add,hit,miss,add_zero]
  have a : unpadded s = unpadded u := by rw [←aux m,m.win.lists.2,aux m.inverse]
  have b := m.win.lists.2
  rw [a] at b
  exact ⟨a,add_left_cancel b⟩

lemma Split.card (m : Split p s t u w) :
    (positive s).card = (positive u).card ∧ (positive t).card = (positive w).card := by
  simpa only [unpadded,Multiset.card_map] using And.intro
    (congrArg Multiset.card m.rows.1) (congrArg Multiset.card m.rows.2)

end D7.State
