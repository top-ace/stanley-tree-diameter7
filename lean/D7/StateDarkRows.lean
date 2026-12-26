import D7.StateCrestProduct

/-!
# Zero rows at two positive centres of positive effective degree

The two sides need not both have positive children. A direct terminal
alone gives positive effective degree. No size filters, separation of
neighbouring sizes, or assignment of a row to a side are required.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma crests_injective {l k : Multiset Row}
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c) (h : crests l = crests k) :
    l=k := by
  have form {a : Multiset Row} (ha : ∀ c ∈ a, validRow c)
      (p : Bi) (hp : p ∈ a.map crest) : p.Monic ∧ Irreducible p := by
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
    exact ⟨(crest_monic _).1,crest_irreducible (ha _ hc)⟩
  have e := UniqueFactorizationMonoid.factors_unique
    (fun p hp => (form hl p hp).2) (fun q hq => (form hk q hq).2) (Associated.of_eq h)
  apply Multiset.map_injective crest_injective
  apply Multiset.rel_eq.mp
  exact e.mono fun p hp q hq he =>
    eq_of_monic_of_associated (form hl p hp).1 (form hk q hq).1 he

lemma valid_joint (s t : Side) : ∀ c ∈ zeroRows s + zeroRows t, validRow c :=
  fun _ hc => (Multiset.mem_add.mp hc).elim valid_zero valid_zero

variable {s t u w : Side}

theorem regular_zero_rows (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows w :=
  crests_injective (valid_joint s t) (valid_joint u w) (crests_eq m h hs ht)

theorem regular_pool (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (hp : positive s + positive t = positive u + positive w) :
    allChildren s t = allChildren u w :=
  combine (regular_zero_rows m h hs ht) hp

theorem regular_no_children (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (hp : positive s + positive t = 0) :
    allChildren s t = allChildren u w := by
  have e := m.count
  have hw := congrArg Multiset.card (packet_weights m h)
  simp only [allChildren,Multiset.card_add,child_profile] at e
  rw [Multiset.card_add] at hw
  rw [Multiset.card_add] at hw
  have hc := congrArg Multiset.card hp
  rw [Multiset.card_add,Multiset.card_zero] at hc
  apply regular_pool m h hs ht
  rw [hp,eq_comm,←Multiset.card_eq_zero,Multiset.card_add]
  omega

end D7.State

