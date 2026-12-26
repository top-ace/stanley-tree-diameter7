import D7.SingleEntry

/-! # The augmented list, including the positive centre as a marked vertex -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

def nodes (s : Trunk.Side) := (childData s).map entry
def marked (t : Trunk.Side) : Entry := (centreType t,direct t)
def network (s t : Trunk.Side) := marked t ::ₘ nodes s
def incidences (A : Multiset Entry) : TypedTable := A.bind fun p => p.2.map (Prod.mk p.1)

structure Linked (s t u v : Trunk.Side) (j : Tag) : Prop extends Free s t u v where
  child : childData t={j}
  otherChild : childData v={j}

variable {s t u v : Trunk.Side} {j : Tag}

lemma free_children (h : zeroRows t=0) : childData t=positive t := by
  rw [←split_children,h,Multiset.map_zero,zero_add]

lemma Free.linked (e : Free s t u v) (n : (children t).card=1) :
    ∃ j, Linked s t u v j := by
  have h : (band t).card=1 := by rw [←n,←band_card,e.free,Multiset.card_zero,zero_add]
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp h
  obtain ⟨c,a,_,b⟩ := single_side hk
  obtain ⟨d,f,_,g⟩ := single_side (e.band_eq.symm.trans hk)
  have row : c=d := by
    have q := e.aggregates.2
    rw [b,g] at q
    exact Multiset.map_injective (show Function.Injective (Prod.mk k : ℕ → Kind × ℕ)
      from fun _ _ he => congrArg Prod.snd he) q
  exact ⟨(k.2,c),e,by rw [free_children e.free,a],by rw [free_children e.symm.free,f,row]⟩

lemma child_ok (h : j∈childData s) : admissible (entry j) := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact ⟨Multiset.card_pos.mpr (Multiset.mem_filter.mp hb).2,row_pos b⟩

lemma mark_ok (h : Alive t) : admissible (marked t) :=
  ⟨centre_positive h,fun _ => State.direct_pos t⟩

lemma nodes_ok (s : Trunk.Side) : ∀ p∈nodes s, admissible p := by
  intro p hp
  obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.mp hp
  exact child_ok hk

lemma network_ok (s : Trunk.Side) (h : Alive t) :
    ∀ p∈network s t, admissible p := by
  intro p hp
  rcases Multiset.mem_cons.mp hp with rfl|hm
  · exact mark_ok h
  exact nodes_ok s p hm

lemma Linked.ok (e : Linked s t u v j) : admissible (entry j) :=
  child_ok (s:=t) (by rw [e.child];simp)

lemma Linked.swap (e : Linked s t u v j) : Linked u v s t j :=
  ⟨e.toFree.symm,e.otherChild,e.child⟩

lemma network_kinds (s t : Trunk.Side) :
    (network s t).map Prod.fst=centreType t ::ₘ childKinds s := by
  rw [network,Multiset.map_cons,nodes,Multiset.map_map]
  rfl

lemma network_edges (s t : Trunk.Side) :
    incidences (network s t)=innerTable s t+darkEdges s := by
  have h : incidences (nodes s)=Deck.edges (childData s) := by
    rw [nodes,incidences,Multiset.bind_map]
    rfl
  rw [incidences,network,Multiset.cons_bind,←incidences,h,←split_children,Deck.edges_add,
    innerTable,RowRec.sideTable,bright_edges,marked,attached,darkEdges]
  dsimp
  ac_rfl

lemma Linked.incidence (e : Linked s t u v j) :
    incidences (network s t)=incidences (network u v) := by
  rw [network_edges,network_edges,e.aggregates.1,darkEdges,darkEdges,e.dark]

lemma Linked.kinds (e : Linked s t u v j) :
    (network s t).map Prod.fst=(network u v).map Prod.fst := by
  rw [network_kinds,network_kinds,e.near]

end D7.Single
