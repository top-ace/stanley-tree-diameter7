import D7.StateFree

/-!
# Undoing the single zero at a centre with one child

The ordinary row product supplies N(c), whereas the cut comparison
supplies N(0 :: c) for such a centre. The latter is injective and
has degree one higher. Matching the maximal degree and cancelling
recovers the entire multiset of centre rows.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk
open RowRec (N monicRow)

def padded (c : Row) := N (0 ::ₘ c)

lemma N_size (c : Row) : (N c).natDegree = c.card := by
  rw [N,natDegree_sub_C,RowRec.monicRow_degree]

lemma padded_size (c : Row) : (padded c).natDegree = c.card + 1 := by
  rw [padded,N_size,Multiset.card_cons]

lemma padded_inj : Function.Injective padded := by
  intro c d he
  exact (Multiset.cons_inj_right 0).mp
    (RowRec.shared_root he (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))

lemma padding_top {s t : Multiset Row} {c : Row} (hc : c ∈ s)
    (hmax : ∀ d ∈ s, d.card ≤ c.card)
    (e : s.map padded + t.map N = t.map padded + s.map N) : c ∈ t := by
  have hm : padded c ∈ t.map padded + s.map N := by
    rw [←e]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,hc,rfl⟩))
  rcases Multiset.mem_add.mp hm with hp|hp
  · obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hp
    exact padded_inj he ▸ hd
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hp
  have hg := congrArg Polynomial.natDegree he
  rw [N_size,padded_size] at hg
  have := hmax d hd
  omega

theorem padding_injective {s t : Multiset Row}
    (e : s.map padded + t.map N = t.map padded + s.map N) : s=t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t=0
    · obtain ⟨hs,ht⟩ : s=0 ∧ t=0 := by simpa using hn
      rw [hs,ht]
    obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card hn
    have h : c ∈ s ∧ c ∈ t := by
      rcases Multiset.mem_add.mp hc with a|a
      · exact ⟨a,padding_top a (fun d hd => hm d (Multiset.mem_add.mpr (.inl hd))) e⟩
      exact ⟨padding_top a (fun d hd => hm d (Multiset.mem_add.mpr (.inr hd))) e.symm,a⟩
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem h.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem h.2
    simp only [Multiset.map_cons] at e
    simp only [←Multiset.singleton_add] at e
    rw [add_add_add_comm,add_add_add_comm ({padded c} : Multiset Uni) (t'.map padded)] at e
    exact congrArg (c ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _) (add_left_cancel e))

def unpadded (s : Side) := (positive s).map Prod.snd

lemma packet_sum (s : Side) :
    (packet s).map Prod.snd = {direct s} + unpadded s := by
  rw [packet,Multiset.map_cons,Multiset.map_map,Multiset.singleton_add,unpadded]
  rfl

lemma rows_split (s : Side) :
    rows s = {centralRow s} + zeroRows s + unpadded s := by
  have e : (children s).map row = (childData s).map Prod.snd := by
    rw [childData,Multiset.map_map]
    rfl
  rw [rows,e,←split_children,Multiset.map_add,Multiset.map_map]
  simp [unpadded,Multiset.singleton_add]

lemma one_padding {s u : Side} (hs : Alive s) (e : matchedSide s u) :
    ({N (centralRow s),padded (direct u)} : Multiset Uni) =
      {N (centralRow u),padded (direct s)} := by
  by_cases h : 2 ≤ (children s).card
  · rw [centralRow,centralRow,e.1,e.2 h]
  have a := Multiset.card_pos.mpr hs
  have n : (children s).card=1 := by omega
  rw [centralRow,centralRow,←e.1,n,Multiset.replicate_one,Multiset.singleton_add,
    Multiset.singleton_add,padded,padded]
  exact Multiset.cons_swap _ _ 0

end D7.State

