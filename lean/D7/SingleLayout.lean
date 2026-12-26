import D7.SingleData
import D7.RowRecAllocated

/-! # Locating the marked centre in a single-bare-centre comparison -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

structure Located (s t u v : Trunk.Side) : Prop extends One s t u v, Prepared s t u v where
  mark : centreType t=centreType v

structure Placed (s t u v : Trunk.Side) : Prop extends Located s t u v where
  last : direct t=direct v

variable {s t u v : Trunk.Side}

lemma kind_card (s : Trunk.Side) : (childKinds s).card=(children s).card := by
  simp [childKinds,childData]

lemma Prepared.card (p : Prepared s t u v) :
    (children s).card=(children u).card ∧ (children t).card=(children v).card := by
  have a := congrArg Multiset.card p.near
  have b := congrArg Multiset.card p.far
  simp only [Multiset.card_cons,kind_card,Nat.succ.injEq] at a b
  exact ⟨a,b⟩

lemma Prepared.dark_type (p : Prepared s t u v) (o : One s t u v) :
    centreType s=centreType u := by
  refine Prod.ext ?_ (o.bare.trans o.bare'.symm)
  change degree s=degree u
  rw [degree_eq,degree_eq,p.card.1,p.tips]

lemma Prepared.wide (p : Prepared s t u v) (o : One s t u v)
    (w : 2≤(children t).card) : direct t=direct v := by
  rcases State.branching_centres o.trees with ⟨_,b⟩|⟨a,b⟩
  · exact b.2 w
  exact (b.2 w).trans (p.tips.symm.trans (a.2 (by rw [p.card.1,←b.1]; exact w)))

lemma Located.placement (e : Located s t u v) : EdgePlacement s t u v := by
  refine ⟨e.dark_type e.toOne,e.mark,.inr ⟨?_,e.far⟩⟩
  exact (Multiset.cons_inj_right _).mp (e.mark ▸ e.near : centreType v ::ₘ childKinds s =
    centreType v ::ₘ childKinds u)

lemma Located.leaves_eq (e : Located s t u v) : leaves t=leaves v := congrArg Prod.snd e.mark

lemma around {s u : Trunk.Side} (e : childKinds s=childKinds u)
    (r : zeroRows s=zeroRows u) (h : direct s=direct u) : neighbours s=neighbours u := by
  rw [child_kinds_split,child_kinds_split,widths,widths,r] at e
  rw [neighbours_parts,neighbours_parts,h,add_left_cancel e]

lemma Located.first (e : Located s t u v) : neighbours s=neighbours u :=
  around (e.placement.layout.resolve_left (by
    intro eq
    exact e.lit ((congrArg Prod.snd eq.symm : leaves t=leaves s).trans e.bare))).1 e.dark e.tips

lemma Placed.second (e : Placed s t u v) : neighbours t=neighbours v :=
  around e.far e.other e.last

def attached (t : Trunk.Side) := (direct t).map (Prod.mk (centreType t))

lemma keep_lit (h : leaves t≠0) :
    keepPositive (typedTable t)=attached t + RowRec.sideTable t := by
  rw [typedTable,Zero.keep_add,keep_branches]
  refine congrArg (· + RowRec.sideTable t) ?_
  apply Multiset.filter_eq_self.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hi
  exact h

lemma Located.table (e : Located s t u v) :
    RowRec.sideTable s + (attached t + RowRec.sideTable t) =
    RowRec.sideTable u + (attached v + RowRec.sideTable v) := by
  have h := congrArg keepPositive (typed_edges e.trees e.placement)
  rw [Zero.keep_add,Zero.keep_add,keep_side e.bare,keep_side e.bare',keep_lit e.lit,keep_lit e.lit'] at h
  exact h

lemma Placed.good (e : Placed s t u v) : BrightGood s t u v := by
  constructor
  · simp only [Multiset.map_add,Deck.bright_types,e.first,e.second]
  have a : attached t=attached v := by rw [attached,attached,e.last,e.mark]
  have h := e.table
  rw [add_left_comm,add_left_comm (RowRec.sideTable u),a] at h
  rw [Deck.edges_add,Deck.edges_add]
  exact add_left_cancel h

end D7.Single
