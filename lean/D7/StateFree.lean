import D7.StateTypedEdges

/-!
# Centres in a wholly positive core

Discard the edges incident with terminals. Count each remaining
endpoint, then subtract one copy of every interior vertex. The excess
is concentrated on the two centres, with multiplicity the number of
their children. Both sides are nonempty at diameter seven.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {m : ℕ}

def largeEnough (m : ℕ) (s : Side) :=
  Trunk.leaves s < m ∧ ∀ i ∈ terminals s, i < m

def excess (m : ℕ) (s : Side) :=
  Multiset.replicate (children s).card (encodeType m (centreType s))

lemma free_children (h : freeSide s) : childData s = positive s := by
  rw [←split_children,h.2,Multiset.map_zero,zero_add]

lemma side_endpoints (hs : Alive s) (hf : freeSide s) (hl : largeEnough m s) :
    endpoints m (encodedSide m s) =
      excess m s + ((childData s).map childType).map (encodeType m) := by
  have hi := encoded_high m (centre_positive hs)
  have bound : ∀ i ∈ direct s + ((positive s).map Prod.snd).sum, i < m := by
    rw [←free_terminals hf]
    exact hl.2
  have small : ∀ i ∈ direct s, i < m := fun i h => bound i (Multiset.mem_add.mpr (.inl h))
  have hb (p : Tag) (hp : p ∈ positive s) : 0 < p.2.card ∧ ∀ j ∈ p.2, j < m := by
    refine ⟨positive_size hp,fun j hj => bound j (Multiset.mem_add.mpr (.inr ?_))⟩
    exact (in_sum_map _ _ _).mpr ⟨p,hp,hj⟩
  have hc : (positive s).card=(children s).card := by
    rw [←free_children hf,childData,Multiset.card_map]
  rw [encodedSide,endpoints_add,retain_terms _ _ small,zero_add,
    retain_children _ _ hi _ hb,hc,free_children hf,excess]

lemma core_endpoints (hs : Alive s) (ht : Alive t) (hf : freeSide s) (hg : freeSide t)
    (hl : largeEnough m s) (hr : largeEnough m t) :
    endpoints m (encodedEdges m s t) =
      (inner s t).map (encodeType m) + (excess m s + excess m t) := by
  rw [encodedEdges,endpoints_cons,retain_high _ (encoded_high m (centre_positive hs))
    (encoded_high m (centre_positive ht)),endpoints_add,side_endpoints hs hf hl,
    side_endpoints ht hg hr,inner,centres,allChildren,Multiset.map_add,Multiset.map_add,
    Multiset.map_add,Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton]
  rw [show ({encodeType m (centreType s),encodeType m (centreType t)} : Row) =
    {encodeType m (centreType s)}+{encodeType m (centreType t)} from (Multiset.singleton_add _ _).symm]
  ac_rfl

lemma code_equal {p q : Kind} (hp : p.2 < m) (hq : q.2 < m)
    (h : encodeType m p = encodeType m q) : p=q := by
  have e := congrArg (· % m) h
  simp only [encodeType,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] at e
  unfold encodeType at h
  rw [e] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)) e

lemma excess_mem {p : Kind} (hs : Alive s) (hl : largeEnough m s) (hp : p.2 < m) :
    encodeType m p ∈ excess m s ↔ p = centreType s := by
  rw [excess,Multiset.mem_replicate]
  have h := Multiset.card_pos.mpr hs
  constructor
  · intro he
    exact code_equal hp hl.1 he.2
  rintro rfl
  exact ⟨h.ne',rfl⟩

lemma free_centres_at (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) (ha : largeEnough m s) (hb : largeEnough m t)
    (hc : largeEnough m u) (hd : largeEnough m w) : centres s t = centres u w := by
  have he := congrArg (endpoints m) (encoded_eq m e hs ht hu hw)
  rw [core_endpoints e.left e.right hs ht ha hb,core_endpoints e.left' e.right' hu hw hc hd,
    e.interior,add_right_inj] at he
  have mem (p : Kind) (hp : p.2 < m) :
      p = centreType s ∨ p = centreType t ↔ p = centreType u ∨ p = centreType w := by
    rw [←excess_mem e.left ha hp,←excess_mem e.right hb hp,
      ←excess_mem e.left' hc hp,←excess_mem e.right' hd hp,
      ←Multiset.mem_add,←Multiset.mem_add,he]
  have a := (mem (centreType s) ha.1).mp (.inl rfl)
  have b := (mem (centreType t) hb.1).mp (.inr rfl)
  have c := (mem (centreType u) hc.1).mpr (.inl rfl)
  have d := (mem (centreType w) hd.1).mpr (.inr rfl)
  unfold centres
  rcases a with a|a <;> rcases b with b|b
  · rw [a,b] at d
    rw [a,b,d.elim id id]
  · rw [a,b]
  · rw [a,b,add_comm]
  rw [a,b] at c
  rw [a,b,c.elim id id]

def boundSide (s : Side) := Trunk.leaves s + (terminals s).sum

lemma large_from (h : boundSide s < m) : largeEnough m s := by
  unfold boundSide at h
  refine ⟨by omega,fun i hi => ?_⟩
  have := Multiset.le_sum_of_mem hi
  omega

theorem free_centres (e : Match s t u w) (hs : freeSide s) (ht : freeSide t) :
    centres s t = centres u w := by
  have h : bothLit s t := ⟨hs.1,ht.1⟩
  obtain ⟨a,b⟩ := (recognize e).mp h
  obtain ⟨c,d⟩ := no_affects e h hs.2 ht.2
  let n := boundSide s + boundSide t + boundSide u + boundSide w + 1
  apply free_centres_at (m:=n) e hs ht ⟨a,c⟩ ⟨b,d⟩ <;> apply large_from <;> unfold n <;> omega

end D7.State

