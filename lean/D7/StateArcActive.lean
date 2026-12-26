import D7.StateArcMissing

/-!
# Positive children on both sides: recovered centre types

If two changed rows of equal width differ, one must fill each side.
The missing-label equations then give opposite inequalities at a
single terminal label. This proves uniqueness whenever both centre
types have already been recovered.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {p q : Tag} {c d : Row} {i j l : ℕ} {s t u w : Side}

lemma Missing.count (h : Missing c s j) (i : ℕ) :
    c.card * ((if i=j then 1 else 0) + (direct s).count i) =
      effective s * c.count i := by
  have e := congrArg (Multiset.count i) h
  rw [Multiset.count_nsmul,Multiset.count_nsmul,Multiset.count_cons] at e
  simpa only [eq_comm,add_comm] using e

lemma Missing.more (h : Missing c s i) (k : Missing d s l)
    (n : c.card=d.card) (e : c ≠ d) (hc : 0 < c.card) (hs : 0 < effective s) :
    d.count i < c.count i := by
  have hi : i ≠ l := by
    rintro rfl
    apply e
    apply row_cancel hs
    rw [←h,←k,n]
  apply Nat.lt_of_mul_lt_mul_left (a:=effective s)
  rw [←h.count,←k.count,←n,ite_eq_left rfl,ite_eq_right hi]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hc

lemma Missing.less (h : Missing c t j) (k : Missing d t l)
    (n : c.card=d.card) (e : i ≠ j) (ht : 0 < effective t) :
    c.count i ≤ d.count i := by
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [←h.count,←k.count,n,ite_eq_right e]
  exact Nat.mul_le_mul_left _ (by split <;> omega)

lemma Split.conflict (a : Split p s t u w) (b : Split q t s w u)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2) : False := by
  obtain ⟨i,j,h,k,he⟩ := a.indices
  obtain ⟨l,v,h',k',_⟩ := b.indices
  exact (h.more k' n e a.change.valid.1 a.win.es).not_ge (k.less h' n he a.win.et)

lemma Window.orient (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2) :
    (Avoids p.2 t ∧ Avoids q.2 s) ∨ (Avoids p.2 s ∧ Avoids q.2 t) := by
  rcases m.covers a with h|h <;> rcases m.covers b with k|k
  · exact (e (h.unique k hs n)).elim
  · exact .inl ⟨k.avoids n.symm e.symm,h.avoids n e⟩
  · exact .inr ⟨k.avoids n.symm e.symm,h.avoids n e⟩
  exact (e (h.unique k ht n)).elim

lemma Window.no_pair_aux (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2)
    (f : Avoids p.2 t ∧ Avoids q.2 s) : False := by
  obtain ⟨hu,hw⟩ := m.active hs ht
  rcases m.inverse.orient hu hw a.symm b.symm n e with g|g
  · exact Split.conflict ⟨m,a,hs,ht,f.1,g.1⟩ ⟨m.turn,b.turn,ht,hs,f.2,g.2⟩ n e
  have a' : Changes s t w u p := by unfold Changes at *; rwa [add_comm (positive w)]
  have b' : Changes s t w u q := by unfold Changes at *; rwa [add_comm (positive w)]
  exact Split.conflict ⟨m.swap,a',hs,ht,f.1,g.1⟩
    ⟨m.swap.turn,b'.turn,ht,hs,f.2,g.2⟩ n e

theorem Window.same_row (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) : p.2=q.2 := by
  by_contra e
  rcases m.orient hs ht a b n e with f|f
  · exact m.no_pair_aux hs ht a b n e f
  exact m.turn.no_pair_aux ht hs a.turn b.turn n e f

theorem Window.known (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (c : centres s t = centres u w) : allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  obtain ⟨q,hq,n,k⟩ := changes_in_fibre hp (m.compare.positive_types c)
  exact k (m.same_row hs ht hp hq n)

theorem active_balanced (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (e : zeroRows s=0 ↔ zeroRows t=0) :
    allChildren s t = allChildren u w := by
  apply Window.known ⟨m,h,active_rate hs,active_rate ht⟩ hs ht
  by_cases a : zeroRows s=0
  · exact free_centres m ⟨h.1,a⟩ ⟨h.2,e.mp a⟩
  exact affected_centres m h a (mt e.mpr a)

end D7.State
