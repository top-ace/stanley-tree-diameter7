import D7.ZeroPairDescend

/-!
# Completion for two isolated zero centres

Choose a common integer packing all terminal and parent labels. The
transverse equation recovers the lower side's edge table when the two
degrees differ. Equal degrees use the symmetric splitting argument.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma valid_bright_table (s : Trunk.Side) : ValidTable (Deck.edges (Deck.bright s)) := by
  intro a ha
  obtain ⟨j,hj,h⟩ := Multiset.mem_bind.mp ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hj
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.ne_zero_iff_exists_mem.mpr ⟨i,hi⟩),row_pos b i hi⟩

lemma packing_exists {l k : TypedTable} (hl : ValidTable l) (hk : ValidTable k) :
    ∃ m : ℕ, 1<m ∧ Packed m l ∧ Packed m k := by
  let f : Kind × ℕ → ℕ := fun x => x.1.2+x.2
  let m := ((l+k).map f).sum+2
  have bound (i : Kind × ℕ) (hi : i ∈ l+k) : i.1.2 < m ∧ i.2 < m := by
    have h : i.1.2+i.2 ≤ ((l+k).map f).sum :=
      Multiset.le_sum_of_mem (show f i ∈ (l+k).map f from Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
    unfold m
    omega
  exact ⟨m,by unfold m;omega,
    fun i hi => ⟨(hl i hi).1,bound i (Multiset.mem_add.mpr (.inl hi))⟩,
    fun i hi => ⟨(hk i hi).1,bound i (Multiset.mem_add.mpr (.inr hi))⟩⟩

theorem separated_table (e : EdgePair s t u v) (o : Oriented s t u v) (d : degree s≠degree t) :
    Deck.edges (Deck.bright s) = Deck.edges (Deck.bright u) := by
  obtain ⟨m,hm,a,b⟩ := packing_exists (valid_bright_table s) (valid_bright_table u)
  apply packed_injective a b
  apply packed_congr a b
  intro x z hx hz
  exact separate_gap hx hz hm e o d

theorem EdgePair.side_good (e : EdgePair s t u v) (d : degree s<degree t) :
    Deck.Good (Deck.bright s) (Deck.bright u) := by
  have o := e.ordered d
  exact ⟨by rw [Deck.bright_types,Deck.bright_types,o.first.1],
    separated_table e o d.ne⟩

theorem EdgePair.small_first (e : EdgePair s t u v) (d : degree s<degree t) :
    allChildren s t=allChildren u v :=
  empty_finish e (e.ordered d) (fun _ => e.side_good d)

theorem EdgePair.recover (e : EdgePair s t u v) : allChildren s t=allChildren u v := by
  rcases lt_trichotomy (degree s) (degree t) with h|h|h
  · exact e.small_first h
  · exact e.equal_degree h
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact e.flip.small_first h

theorem bare_edge_children (m : Trunk.Match s t u v) (a : BarePair s t)
    (hs : widths s=0) (ht : widths t=0) : allChildren s t=allChildren u v := by
  have n : nu s t=1 := by rw [nu,bare_edge_case a hs ht,matching]
  have b : BareMatch s t u v := ⟨m,a,(star_centre_count m n).mp a⟩
  rcases b.orient_edge hs ht with e|e
  · exact e.recover
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact e.recover

theorem bare_one_children (m : Trunk.Match s t u v) (a : BarePair s t) (n : nu s t=1) :
    allChildren s t=allChildren u v := by
  by_cases h : widths s≠0 ∨ widths t≠0
  · exact bare_star_children m a n h
  push Not at h
  exact bare_edge_children m a h.1 h.2

open SimpleGraph
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem bare_one_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (p : Geometry.Presentation G 2) (a : BarePair p.s p.t)
    (n : nu p.s p.t=1) : Nonempty (G ≃g H) := by
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact bare_one_children (observations hg hh hd e p q) a n

end D7.Zero
