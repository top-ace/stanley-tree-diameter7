import D7.RowRecNarrow

/-!
# Feeding the finite profile cases

The multiplicity list, the spare count, and both flags are computed from
the actual two sides. The feasibility constraints therefore carry no
unstated witness about which sizes changed.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def copies (B V : Side) (h p : ℕ) : List ℕ :=
  (remaining B V h p).toList.map fun q => (profile B).count q

def unused (B V : Side) (h p : ℕ) :=
  B.card-((profile B).count p+(copies B V h p).sum)

lemma copies_length (B V : Side) (h p : ℕ) :
    (copies B V h p).length=(remaining B V h p).card := by
  rw [copies,List.length_map,Finset.length_toList]

lemma copies_sum (B V : Side) (h p : ℕ) :
    (copies B V h p).sum=∑ q ∈ remaining B V h p, (profile B).count q := by
  rw [copies,←Multiset.sum_coe,←Multiset.map_coe,Finset.coe_toList]
  rfl

lemma copies_count (B V : Side) (h p k : ℕ) :
    (copies B V h p).count k =
      ((remaining B V h p).filter fun q => (profile B).count q=k).card := by
  rw [copies,←Multiset.coe_count,←Multiset.map_coe,Finset.coe_toList,Multiset.count_map]
  have e : (fun q => k=(profile B).count q) = (fun q => (profile B).count q=k) := by
    funext q; exact propext eq_comm
  simp only [e]
  rfl

lemma copies_total (B V : Side) (h p : ℕ) :
    (profile B).count p+(copies B V h p).sum+unused B V h p=B.card := by
  unfold unused
  apply Nat.add_sub_of_le
  have le := subset_cost (profile B) (insert p (remaining B V h p))
  rw [Finset.sum_insert (by simp [remaining] : p∉remaining B V h p),profile_card] at le
  rwa [copies_sum]

variable {A B U V : Side} {h p : ℕ}

lemma Narrow.copy_min (e : Narrow A B U V h p) :
    ∀ x∈copies B V h p, minimumRows h≤x := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  exact e.min_size (Finset.mem_toList.mp hq)

lemma Narrow.total_count (e : Narrow A B U V h p) :
    (copies B V h p).length+mark (totalSizes A B U V h) p=(totalSizes A B U V h).card := by
  rw [copies_length,e.same_remaining,card_mark]

lemma Narrow.copy_cost (e : Narrow A B U V h p) :
    B.card≤h*((copies B V h p).length+mark (movingSide B V h) p)+(A.card-1) := by
  rw [copies_length,remaining,card_mark]
  have hb := (e.data.budgets e.order).2.2
  rw [e.rank] at hb
  unfold movingSide
  omega

def tripleSet (B V : Side) (p : ℕ) :=
  (remaining B V 2 p).filter fun q => (profile B).count q=3

lemma Narrow.others_triple (e : Narrow A B U V 2 p) :
    tripleSet B V p ⊆ totalSizes A B U V 2 ∧ ∀ q∈tripleSet B V p, tripleAt A B q := by
  constructor
  · intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    rw [e.same_remaining] at hm
    exact Finset.mem_of_mem_erase hm
  · intro q hq
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hq
    exact Or.inr ⟨hc,(e.small q (Finset.mem_erase.mp hm).1).le⟩

theorem Narrow.feasible (e : Narrow A B U V h p) :
    Profiles.Feasible h (minimumRows h) A.card ((profile A).count p) ((profile B).count p)
      (mark (movingSide B V h) p) (mark (totalSizes A B U V h) p)
      (unused B V h p) (copies B V h p) := by
  have lim (hr : mark (totalSizes A B U V h) p=1) :=
    e.data.prefix e.order e.weak p (mark_mem.mp hr) (Or.inr e.rank)
  refine ⟨e.order.upper,e.cost,(Multiset.count_le_card _ _).trans (profile_card A).le,
    mark_bound _ _,mark_bound _ _,?_,?_,?_,?_,?_,e.copy_min,?_,?_,?_,?_,?_,?_⟩
  · intro hr
    exact mark_mem.mpr (e.cancellation (mark_zero.mp hr))
  · intro hg
    exact moving_cost (fun z => (e.data.relation e.order z).right) (mark_mem.mp hg)
  · intro hr
    simpa only [group_card] using! (lim hr).1 e.onLeft
  · intro hr hg
    simpa only [group_card] using! (lim hr).2 (mark_mem.mp hg)
  · intro _ hg low
    have off := group_identified e.data.right e.order.lowB (e.data.sizes e.order).pos
      low (mark_zero.mp hg)
    exact isolated_minimum e.order.lower e.data.positiveA e.data.left e.order.lowA e.weak off e.onLeft
  · rw [e.total_count,←e.rank]
    exact (e.data.budgets e.order).2.1
  · rw [copies_total]; exact e.copy_cost
  · rw [copies_total]; exact e.data.ordered
  · intro hc hp
    rw [e.total_count] at hc
    have he := e.data.no_extra e.order hc p
    rw [group_card,group_card] at he
    exact he.resolve_left (not_le.mpr hp)
  · rintro rfl
    rw [copies_count]
    exact e.data.all_triples e.order e.weak _ e.others_triple.1 e.rank e.others_triple.2
  · rintro rfl ha hr _ hb
    rw [copies_count]
    have co := e.data.all_triples e.order e.weak (insert p (tripleSet B V p))
      (Finset.insert_subset (mark_mem.mp hr) e.others_triple.1) e.rank (by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl|hm
        · exact Or.inl ⟨ha,hb⟩
        · exact e.others_triple.2 _ hm)
    rw [Finset.card_insert_of_notMem (by simp [tripleSet,remaining] : p∉tripleSet B V p)] at co
    change (tripleSet B V p).card≤1
    omega

end D7.RowRec
