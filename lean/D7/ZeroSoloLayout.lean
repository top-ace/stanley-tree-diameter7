import D7.ZeroSoloMass

/-!
# Finding the only positive child

The centre carrying this child is recognizable when the zero-child
counts differ. If an alternative orientation is possible, the matched
branching hints show that the centre degrees coincide. The edge table
can then be read without that orientation and determines the child's
entire row, including the case of a single terminal.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Solo (s t : Trunk.Side) : Prop where
  one : (positive s).card = 1
  other : positive t=0

variable {s t u v : Trunk.Side}

lemma Solo.count (h : Solo s t) : countBright s t = 1 := by
  simp [countBright,h.one,h.other]

lemma Solo.active (h : Solo s t) : positive s ≠ 0 :=
  Multiset.card_pos.mp (by rw [h.one];omega)

lemma solo_cases (h : countBright s t=1) : Solo s t ∨ Solo t s := by
  unfold countBright at h
  by_cases e : (positive s).card=1
  · exact .inl ⟨e,Multiset.card_eq_zero.mp (by omega)⟩
  exact .inr ⟨by omega,Multiset.card_eq_zero.mp (by omega)⟩

lemma Solo.branching (h : Solo s t) (hw : widths s ≠ 0) : 2 ≤ (children s).card := by
  have hp := Multiset.card_pos.mpr hw
  rw [zero_child_count,h.one]
  omega

lemma Solo.types (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (hc : centres s t=centres u v) : (positive s).map childType=(positive u).map childType := by
  simpa only [a.other,b.other,add_zero] using m.positive_types hc

lemma Solo.placement (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : EdgePlacement s t u v := by
  refine ⟨e.centres.1,e.centres.2,.inr ?_⟩
  rw [child_kinds_split,child_kinds_split,child_kinds_split,child_kinds_split,e.sizesA,e.sizesB,
    a.types b m (aligned_centres e),a.other,b.other]
  exact ⟨rfl,rfl⟩

lemma Solo.cross_counts (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) :
    (widths s).card = (widths t).card ∧ State.matchedSide s u ∧ State.matchedSide t v := by
  have f : (children s).card ≠ (children v).card := by
    rw [zero_child_count,zero_child_count,a.one,b.other,Multiset.card_zero,e.sizesA]
    omega
  obtain ⟨l,r⟩ := (State.branching_centres m).resolve_right (fun h => f h.1.1)
  refine ⟨?_,l,r⟩
  have k := l.1
  rw [zero_child_count,zero_child_count,a.one,b.one,←e.sizesB] at k
  omega

lemma Solo.cross_degree (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) :
    degree s = degree t := by
  have h := (a.cross_counts b m e).2.1
  rw [e.headB,degree_eq,degree_eq,h.1,h.2 (a.branching hw)]

lemma edges_without_empty (A : Deck.Bag) :
    Deck.edges (A.filter fun a => a.2 ≠ 0) = Deck.edges A := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons a A ih =>
    by_cases ha : a.2=0 <;> simp [ha,Deck.edges] at ih ⊢ <;> exact ih

lemma bright_edges (s : Trunk.Side) : Deck.edges (Deck.bright s) = Deck.edges (positive s) := by
  rw [←real_children,edges_without_empty]

lemma only_child {a b : Tag} (h : childType a = childType b)
    (e : Deck.edges {a} = Deck.edges {b}) : a=b := by
  refine Prod.ext (congrArg Prod.snd h) ?_
  have k := congrArg (Multiset.map Prod.snd) e
  simpa [Deck.edges,Multiset.map_map] using k

lemma Solo.read (a : Solo s t) (b : Solo u v)
    (hk : (positive s).map childType=(positive u).map childType)
    (he : Deck.edges (Deck.bright s + Deck.bright t) =
      Deck.edges (Deck.bright u + Deck.bright v)) : positive s=positive u := by
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp a.one
  obtain ⟨k,hl⟩ := Multiset.card_eq_one.mp b.one
  rw [Deck.edges_add,Deck.edges_add,bright_edges,bright_edges,bright_edges,bright_edges,
    a.other,b.other,hj,hl] at he
  rw [hj,hl,Multiset.map_singleton,Multiset.map_singleton] at hk
  rw [hj,hl,only_child (Multiset.singleton_inj.mp hk) (add_right_cancel he)]

lemma Solo.equal (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) : positive s=positive u :=
  a.read b (a.types b m (aligned_centres e))
    (positive_edges m (a.placement b m e) e.left e.right)

lemma Solo.cross_equal (a : Solo s t) (b : Solo u v) (m : Trunk.Match s t u v)
    (e : Aligned s t v u) (hw : widths s ≠ 0) : positive s=positive u := by
  have hc : centreType s=centreType t :=
    Prod.ext (a.cross_degree b m e hw) (e.left.1.trans e.left.2.symm)
  have h : EdgePlacement s t v u := ⟨e.centres.1,e.centres.2,.inl hc⟩
  have he := positive_edges (exchange_right m) h e.left e.right
  rw [add_comm (Deck.bright v)] at he
  have hk := aligned_centres e
  rw [centres,centres,add_comm ({centreType v} : Multiset Kind),←centres,←centres] at hk
  exact a.read b (a.types b m hk) he

end D7.Zero
