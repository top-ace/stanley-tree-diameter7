import D7.SingleHigh

/-! # The pole bound for a difference of marked lists -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {N : ℕ}

def darkEdges (s : Trunk.Side) := Deck.edges ((zeroRows s).map (Prod.mk 0))

lemma decompose_table (s : Trunk.Side) :
    typedTable s = attached s + (darkEdges s + sideTable s) := by
  rw [typedTable,←split_children,Deck.edges_add,attached,darkEdges,sideTable,bright_edges]

lemma band_eq_kinds (h : zeroRows t=0) : childKinds t=band t := by
  simp [child_kinds_split,widths,h,band]

abbrev cost := tableCost formalY labelZ
abbrev centerShare (s : Trunk.Side) := typeShare formalY labelZ (centreType s)
abbrev listShare := shares formalY labelZ

lemma Free.cost_eq (e : Free s t u v) :
    cost (innerTable s t) - cost (innerTable u v) =
    cost (sideTable v) - cost (sideTable t) +
    (centerShare v-centerShare t)*listShare (band t) := by
  have h := all_edges_eq formalY labelZ e.trees formal_regular (varY_ne _) (variable_constant_ne _)
  have ht : attached s=attached u := by rw [attached,attached,e.tips,e.dark_type e.toOne]
  have ha : darkEdges s=darkEdges u := by rw [darkEdges,darkEdges,e.dark]
  have hb : darkEdges t=darkEdges v := by rw [darkEdges,darkEdges,e.other]
  have f := congrArg listShare e.near
  have cs (r : Kind) (b : Multiset Kind) :
      listShare (r ::ₘ b)=typeShare formalY labelZ r + listShare b := by
    simp [listShare,shares]
  rw [cs,cs] at f
  simp only [allEdges,side_table,decompose_table,Zero.table_add,ht,ha,hb,e.dark_type e.toOne,
    band_eq_kinds e.free,band_eq_kinds e.symm.free,←e.band_eq] at h
  unfold cost centerShare listShare innerTable
  rw [Zero.table_add,Zero.table_add]
  unfold listShare at f
  linear_combination h-typeShare formalY labelZ (centreType u)*f

lemma band_pos {k : Kind} (h : k∈band t) : 0<k.1 := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
  exact State.positive_size hp

lemma parent_mem {r : Kind × ℕ} (hr : r∈sideTable t) : r.1∈band t := by
  rw [sideTable,bright_edges] at hr
  obtain ⟨p,hp,h⟩ := Multiset.mem_bind.mp hr
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.mem_map.mpr ⟨p,hp,rfl⟩

lemma low_far (h : ∀ k∈band t, k.1≤N) : LowPoles N (cost (sideTable t)) := by
  intro a ha
  apply reg_list
  intro r hr
  have hm := parent_mem hr
  have p := band_pos hm
  exact (reg_share p (ha r.1 p (h _ hm))).mul
    (by rw [labelZ,terminal_const];exact reg_const a _)

lemma Free.low_near (e : Free s t u v) (h : ∀ k∈band t, k.1≤N)
    (l : degree t≤N) (r : degree v≤N) :
    LowPoles N (cost (innerTable s t) - cost (innerTable u v)) := by
  rw [e.cost_eq]
  intro a ha
  have hv : ∀ k∈band v, k.1≤N := e.band_eq ▸ h
  have b (j : Trunk.Side) (hj : Alive j) (d : degree j≤N) : RegularAt a (centerShare j) :=
    reg_share (centre_positive hj) (ha _ (centre_positive hj) d)
  refine ((low_far hv a ha).sub (low_far h a ha)).add
    (((b v e.trees.right' r).sub (b t e.trees.right l)).mul ?_)
  apply reg_list
  intro k hk
  exact reg_share (band_pos hk) (ha k (band_pos hk) (h k hk))

lemma inner_valid (m : Alive t) : ValidTable (innerTable s t) := by
  intro r hr
  rcases Multiset.mem_add.mp hr with hr|hr
  · exact side_table_valid s _ hr
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hr
  exact ⟨centre_positive m,State.direct_pos _ hi⟩

end D7.Single
