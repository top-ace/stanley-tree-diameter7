import D7.StateDegrees
import D7.Comparison

/-!
# The final degree obstruction when a centre could be replaced

A zero child with row {1} contributes an edge with both endpoints
of original degree two. Such an edge is impossible if both opposite
centres have degree at least three and no terminal under a child
has label one. Direct terminals at the centres do not affect this
test, nor do any of the original leaf edges.
-/

noncomputable section
namespace D7.State
open D7.Trunk

lemma in_sum_map {α β : Type} (s : Multiset α) (f : α → Multiset β) (p : β) :
    p ∈ (s.map f).sum ↔ ∃ a ∈ s, p ∈ f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add,ih]
    simp

lemma ends_one (a b : ℕ) : (1,1) = ends a b ↔ a=1 ∧ b=1 := by
  by_cases h : a ≤ b <;> simp [ends,h,eq_comm,and_comm]

lemma under_star (v : Trunk.Star) : (1,1) ∉ under 1 v := by
  change (1,1) ∉ (v.map fun _ : Unit => ends v.card 0 ::ₘ (0 : EdgeList)).sum
  rw [in_sum_map]
  simp [ends_one]

lemma under_limb (b : Limb) :
    (1,1) ∈ under 2 b ↔ b.card=1 ∧ 1 ∈ row b := by
  change (1,1) ∈ (b.map fun a : Trunk.Star => ends b.card a.card ::ₘ under 1 a).sum ↔ _
  rw [in_sum_map]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨hb,hc⟩ := (ends_one _ _).mp ((Multiset.mem_cons.mp e).resolve_right (under_star a))
    refine ⟨hb,Multiset.mem_map.mpr ⟨a,Multiset.mem_filter.mpr ⟨ha,?_⟩,hc⟩⟩
    exact Multiset.card_pos.mp (by omega)
  rintro ⟨h,he⟩
  obtain ⟨a,ha,hc⟩ := Multiset.mem_map.mp he
  exact ⟨a,(Multiset.mem_filter.mp ha).1,
    Multiset.mem_cons.mpr (.inl ((ends_one _ _).mpr ⟨h,hc⟩))⟩

lemma within_one (s : Side) : (1,1) ∈ within (n:=2) s ↔
    ∃ b ∈ s, (s.card=1 ∧ b.card=1) ∨ (b.card=1 ∧ 1 ∈ row b) := by
  change (1,1) ∈ (s.map fun b : Limb => ends s.card b.card ::ₘ under 2 b).sum ↔ _
  simp only [in_sum_map,Multiset.mem_cons,ends_one,under_limb]

lemma witness_one {s : Side} (h : ({1}:Row) ∈ zeroRows s) :
    (1,1) ∈ within (n:=2) s := by
  obtain ⟨b,hb,hr⟩ := Multiset.mem_map.mp h
  obtain ⟨hc,hl⟩ := Multiset.mem_filter.mp hb
  refine (within_one s).mpr ⟨b,(Multiset.mem_filter.mp hc).1,.inr ⟨?_,?_⟩⟩
  · rw [←total_size,hl,hr,Multiset.card_singleton,zero_add]
  rw [hr]; simp

lemma avoid_one {s : Side} (hs : s.card ≠ 1) (he : 1 ∉ tips s) :
    (1,1) ∉ within (n:=2) s := by
  intro h
  obtain ⟨b,hb,hp⟩ := (within_one s).mp h
  rcases hp with ⟨hc,_⟩|⟨_,hr⟩
  · exact hs hc
  exact he ((in_sum_map s row 1).mpr ⟨b,hb,hr⟩)

theorem final_obstruction {s t u w : Side} (m : Match s t u w)
    (h : ({1}:Row) ∈ zeroRows s + zeroRows t)
    (hu : u.card ≠ 1) (hw : w.card ≠ 1) (he : 1 ∉ tips u + tips w) : False := by
  have hm : (1,1) ∈ degreePairs (n:=2) s t := by
    apply Multiset.mem_cons_of_mem
    exact Multiset.mem_add.mpr ((Multiset.mem_add.mp h).imp witness_one witness_one)
  rw [degree_pairs_eq m.cuts] at hm
  change (1,1) ∈ ends u.card w.card ::ₘ (within (n:=2) u + within (n:=2) w) at hm
  rw [Multiset.mem_cons,ends_one,Multiset.mem_add] at hm
  rw [Multiset.mem_add,not_or] at he
  rcases hm with ⟨e,_⟩|e|e
  · exact hu e
  · exact avoid_one hu he.1 e
  exact avoid_one hw he.2 e

end D7.State

