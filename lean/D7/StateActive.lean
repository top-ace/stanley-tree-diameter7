import D7.StateOne

/-!
# Reading the active centre from the positive packets

A positive child always has row length equal to its effective
degree. A positive centre with positive children has strictly
shorter row. If only one centre has such a row, it is identified
without a choice of ordering for the two trees.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def shorter (p : Tag) := p.2.card < p.1
def activePacket (s : Side) : Multiset Tag :=
  if positive s = 0 then 0 else {(effective s,direct s)}

lemma detect_packet (s : Side) :
    ((packet s).filter fun p => p.2.card < p.1) = activePacket s := by
  have e : (((positive s).map fun j => (j.2.card,j.2)).filter
      fun p => p.2.card < p.1) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro p hp
    obtain ⟨hm,hh⟩ := Multiset.mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
    exact Nat.lt_irrefl _ hh
  rw [packet,Multiset.filter_cons,e,activePacket]
  by_cases h : positive s = 0
  · simp [effective,h]
  simp [effective,h,Multiset.card_pos.mpr h]

variable {s t u w : Side}

lemma active_packets (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    activePacket s + activePacket t = activePacket u + activePacket w := by
  have e := congrArg (Multiset.filter fun p : Tag => p.2.card < p.1) (positive_packets m h hs ht)
  simp only [Multiset.filter_add,detect_packet] at e
  exact e

lemma one_direct_pair (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (a : positive s = 0) (b : positive t ≠ 0) :
    (positive u=0 ∧ positive w≠0 ∧ effective t=effective w ∧ direct t=direct w) ∨
    (positive w=0 ∧ positive u≠0 ∧ effective t=effective u ∧ direct t=direct u) := by
  have e := active_packets m h hs ht
  by_cases c : positive u=0 <;> by_cases d : positive w=0 <;>
    simp [activePacket,a,b,c,d] at e ⊢
  · exact e
  · exact e

lemma one_aligned (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (a : positive s=0) (b : positive t≠0) (c : positive u=0) :
    direct s = direct u ∧ direct t = direct w ∧ effective t=effective w := by
  have e := (one_direct_pair m h hs ht a b).resolve_right (fun p => p.2.1 c)
  have eq := (regular_lists m h hs ht).1
  rw [directPair,directPair,e.2.2.2] at eq
  exact ⟨Multiset.singleton_inj.mp (add_right_cancel eq),e.2.2.2,e.2.2.1⟩

theorem regular_coupled_unique (m : Coupled s t u w)
    (a : positive s=0) (b : positive t≠0) (d : effective s ≠ effective t) :
    allChildren s t = allChildren u w := by
  have one {u w : Side} (h : Match s t u w) (l : Matched s u) (r : Matched t w) :
      allChildren s t = allChildren u w := by
    have c : positive u=0 := (one_direct_pair h m.lit m.es m.et a b).elim And.left
      (fun e => (d (l.rate.trans e.2.2.1.symm)).elim)
    obtain ⟨i,j,_⟩ := one_aligned h m.lit m.es m.et a b c
    exact one_positive_pool h m.lit ⟨l,i⟩ ⟨r,j⟩ a
  rcases couple_match m with ⟨l,r⟩|⟨l,r⟩
  · exact one m.compare l r
  exact (one (Zero.exchange_right m.compare) l r).trans (add_comm _ _)

end D7.State

