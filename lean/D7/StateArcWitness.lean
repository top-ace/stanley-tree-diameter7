import D7.StateArcLines

/-!
# Necessary conditions for a discrepancy of positive tags

A changed row must hit a whole side for every choice of moving
root. If the total type multiset is known, a second changed row
of the very same width is forced. The two different rows must
then account for opposite sides.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

variable {s t u w : Side} {p q : Tag}

def Changes (s t u w : Side) (p : Tag) :=
  (positive s+positive t).count p ≠ (positive u+positive w).count p

def Covers (c : Row) (s : Side) :=
  ∀ p ∈ positive s, p.2.card • c = c.card • p.2

def Varied (s : Side) :=
  ∃ p ∈ positive s, ∃ q ∈ positive s, p.2.card • q.2 ≠ q.2.card • p.2

lemma valid_positive (hp : p ∈ positive s) : validRow p.2 := by
  refine ⟨positive_size hp,?_⟩
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hp
  exact row_pos b

lemma Changes.symm (e : Changes s t u w p) : Changes u w s t p := Ne.symm e

lemma Changes.valid (e : Changes s t u w p) : validRow p.2 := by
  have h : p ∈ positive s+positive t ∨ p ∈ positive u+positive w := by
    rw [←Multiset.count_pos,←Multiset.count_pos]
    unfold Changes at e
    omega
  exact h.elim (fun k => (Multiset.mem_add.mp k).elim valid_positive valid_positive)
    (fun k => (Multiset.mem_add.mp k).elim valid_positive valid_positive)

lemma Window.changed (m : Window s t u w)
    (e : allChildren s t ≠ allChildren u w) : ∃ p, Changes s t u w p := by
  by_contra! h
  apply e
  apply regular_pool m.compare m.lit m.es m.et
  exact Multiset.ext.mpr fun p => of_not_not (h p)

lemma Window.whole {K : Type} [Field K] [CharZero K] {r : Arc K}
    (m : Window s t u w) (e : Changes s t u w p) (h : r.Generic) (a : r.hit p.2) :
    r.whole s ∨ r.whole t := by
  by_contra! k
  have f : r.Focus := ⟨h,_,e.valid,a⟩
  have eq := congrArg (Multiset.count p) (f.group_pair m k.1 k.2)
  apply e
  simpa only [Arc.group,←Multiset.filter_add,Multiset.count_filter,ite_eq_left a] using eq

lemma Window.covers (m : Window s t u w) (e : Changes s t u w p) :
    Covers p.2 s ∨ Covers p.2 t := by
  obtain ⟨r,h,a⟩ := moving_root e.valid
  exact (m.whole e h a).imp (fun b j hj => h.ratio a (b j hj))
    (fun b j hj => h.ratio a (b j hj))

lemma row_cancel {a b : Row} {n : ℕ} (hn : 0<n) (h : n • a = n • b) : a=b := by
  apply Multiset.ext.mpr
  intro i
  have e := congrArg (Multiset.count i) h
  rw [Multiset.count_nsmul,Multiset.count_nsmul] at e
  exact Nat.eq_of_mul_eq_mul_left hn e

lemma Covers.unique {c d : Row} (h : Covers c s) (k : Covers d s)
    (hs : positive s ≠ 0) (e : c.card = d.card) : c=d := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hs
  apply row_cancel (positive_size hp)
  rw [h p hp,k p hp,e]

lemma Varied.active (h : Varied s) : positive s ≠ 0 := by
  obtain ⟨p,hp,_⟩ := h
  intro e
  rw [e] at hp
  exact Multiset.notMem_zero _ hp

lemma Varied.avoids (h : Varied s) {c : Row} (hc : validRow c) : ¬ Covers c s := by
  intro k
  obtain ⟨p,hp,q,hq,e⟩ := h
  apply e
  apply row_cancel hc.1
  rw [smul_comm c.card p.2.card,smul_comm c.card q.2.card,←k q hq,←k p hp,smul_comm]

lemma changes_in_fibre (e : Changes s t u w p)
    (k : (positive s+positive t).map childType = (positive u+positive w).map childType) :
    ∃ q, Changes s t u w q ∧ p.2.card = q.2.card ∧ p.2 ≠ q.2 := by
  let pred := fun j => childType p = childType j
  have f := congrArg (Multiset.count (childType p)) k
  rw [Multiset.count_map,Multiset.count_map] at f
  have ex (a b : Multiset Tag) (h : a.count p < b.count p)
      (hh : (a.filter pred).card = (b.filter pred).card) :
      ∃ q, b.count q < a.count q ∧ pred q := by
    by_contra! g
    have he : a.filter pred ≤ b.filter pred := by
      apply Multiset.le_iff_count.mpr
      intro j
      rw [Multiset.count_filter,Multiset.count_filter]
      split
      next hj => exact le_of_not_gt (fun hn => g j hn hj)
      exact le_refl _
    have hq := congrArg (Multiset.count p) (Multiset.eq_of_le_of_card_le he hh.ge)
    rw [Multiset.count_filter,Multiset.count_filter,ite_eq_left (show pred p from rfl),
      ite_eq_left (show pred p from rfl)] at hq
    exact h.ne hq
  have a : ∃ q, Changes s t u w q ∧ q ≠ p ∧ pred q := by
    unfold Changes at *
    rcases Ne.lt_or_gt e with g|g
    · obtain ⟨q,hq,i⟩ := ex _ _ g f
      exact ⟨q,hq.ne',by rintro rfl; omega,i⟩
    obtain ⟨q,hq,i⟩ := ex _ _ g f.symm
    exact ⟨q,hq.ne,by rintro rfl; omega,i⟩
  obtain ⟨q,hq,hp,i⟩ := a
  exact ⟨q,hq,congrArg Prod.fst i,fun j => hp (Prod.ext (congrArg Prod.snd i).symm j.symm)⟩

theorem Window.varied (m : Window s t u w) (a : Varied s) (b : Varied t) :
    allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  exact (m.covers hp).elim (a.avoids hp.valid) (b.avoids hp.valid)

theorem Window.one_varied (m : Window s t u w) (a : Varied s ∨ Varied t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) (c : centres s t = centres u w) :
    allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  obtain ⟨q,hq,n,k⟩ := changes_in_fibre hp (m.compare.positive_types c)
  rcases a with a|a
  · exact k (((m.covers hp).resolve_left (a.avoids hp.valid)).unique
      ((m.covers hq).resolve_left (a.avoids hq.valid)) ht n)
  exact k (((m.covers hp).resolve_right (a.avoids hp.valid)).unique
    ((m.covers hq).resolve_right (a.avoids hq.valid)) hs n)

end D7.State
