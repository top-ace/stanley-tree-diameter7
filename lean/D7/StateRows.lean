import D7.Comparison

/-!
# Rows at the second pruning

A centre has one zero root per surviving child and one reciprocal
root per terminal neighbour. A child has no zero root. The sum of all
the rows consists of the complete terminal list and the prescribed
number of zeros.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def centralRow (s : Side) : Row :=
  Multiset.replicate (children s).card 0 + direct s

def rows (s : Side) : Multiset Row :=
  centralRow s ::ₘ (children s).map row

lemma centre_card (s : Side) : (centralRow s).card = (active s).card := by
  have h := congrArg Multiset.card (split_active s)
  rw [Multiset.card_add] at h
  rw [centralRow,Multiset.card_add,Multiset.card_replicate,direct,Multiset.card_map,add_comm,h]

lemma direct_pos (s : Side) {p : ℕ} (hp : p ∈ direct s) : 0 < p := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨ha,hr⟩ := Multiset.mem_filter.mp hb
  have h := Multiset.card_pos.mpr (Multiset.mem_filter.mp ha).2
  rwa [←total_size,hr,Multiset.card_zero,add_zero] at h

lemma rows_pos {s : Side} (hs : Alive s) : ∀ c ∈ rows s, 0 < c.card := by
  intro c hc
  rw [rows,Multiset.mem_cons] at hc
  rcases hc with rfl|hc
  · rw [centre_card]; exact centre_positive hs
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2

lemma all_rows_pos {s t : Side} (hs : Alive s) (ht : Alive t) :
    ∀ c ∈ rows s + rows t, 0 < c.card :=
  fun c hc => (Multiset.mem_add.mp hc).elim (rows_pos hs c) (rows_pos ht c)

lemma tip_rows (s : Side) : ((children s).map row).sum = tips s := by
  rw [tips_eq,childData,Multiset.map_map]
  rfl

lemma row_sum_eq (s : Side) :
    (rows s).sum = Multiset.replicate (children s).card 0 + terminals s := by
  rw [rows,Multiset.sum_cons,tip_rows,centralRow,terminals,add_assoc]

lemma combined_rows (s t : Side) :
    (rows s + rows t).sum =
      Multiset.replicate (allChildren s t).card 0 + (terminals s + terminals t) := by
  rw [Multiset.sum_add,row_sum_eq,row_sum_eq,allChildren,childData,childData,
    Multiset.card_add,Multiset.card_map,Multiset.card_map,Multiset.replicate_add]
  ac_rfl

theorem equal_row_sum {s t u w : Side} (h : Match s t u w) :
    (rows s + rows t).sum = (rows u + rows w).sum := by
  rw [combined_rows,combined_rows,h.count,h.tips]

end D7.State

