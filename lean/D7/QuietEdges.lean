import D7.QuietPole

/-! # The residue of the edge table at a positive centre -/
noncomputable section
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_poly at_zero at_sum)

variable {s t u v : Side} {b k : Kind}

def neighbourReading (b : Kind) (s : Side) :=
  tipShares (scaleB b) (direct s)+tipShares (scaleA b) (widths s)

lemma zero_type {p : ℕ} (hh : 0<b.2) (hp : 0<p) :
    AtValue 0 (typeShare (scaleY b) (scaleZ b) (p,0)) (response (scaleA b^p)) := by
  have e := at_share b (p,0) (scalar_ne_one _ _ (by
    simp only [mul_zero]
    exact (Nat.mul_pos hh hp).ne))
  simpa only [scalar,pow_zero,mul_one] using e

lemma zero_shares (hh : 0<b.2) (h : positive s=0) :
    AtValue 0 (shares (scaleY b) (scaleZ b) (childKinds s)) (tipShares (scaleA b) (widths s)) := by
  rw [child_kinds_split,h,Multiset.map_zero,add_zero,shares,Multiset.map_map,tipShares]
  exact at_sum _ _ _ fun p hp => zero_type hh (widths_positive s p hp)

lemma child_edge_type {r : Kind × ℕ} (h : positive s=0) (hr : r∈Deck.edges (childData s)) :
    r.1.2=0 ∧ 0<r.1.1 := by
  rw [←split_children,h,add_zero] at hr
  obtain ⟨p,hp,f⟩ := Multiset.mem_bind.mp hr
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp f
  exact ⟨rfl,zero_row_positive hc⟩

lemma inside_at (hh : 0<b.2) (h : positive s=0) :
    AtValue 0 (formalY*tableCost (scaleY b) (scaleZ b) (Deck.edges (childData s))) 0 := by
  let L := Deck.edges (childData s)
  have m : AtValue 0 (tableCost (scaleY b) (scaleZ b) L)
      (L.map fun r => response (scaleA b^r.1.1)*response (scaleB b^r.2)).sum := by
    unfold tableCost
    apply at_sum
    rintro ⟨⟨p,j⟩,i⟩ hr
    obtain ⟨f,g⟩ := child_edge_type h hr
    change j=0 at f
    subst j
    rw [scaleZ,terminal_const]
    exact (zero_type hh g).mul (at_literal _ _)
  simpa only [formalY,L,zero_mul] using (at_var 0).mul m

lemma side_at (hh : 0<b.2) (h : positive s=0) (m : Alive s) :
    AtValue 0 (formalY*sideEdges (scaleY b) (scaleZ b) s)
      (residueAt b (centreType s)*neighbourReading b s) := by
  have t := at_residue b (centreType s) (centre_positive m)
  rw [side_table,typedTable,Zero.table_add,table_part,local_tips,mul_add,mul_add,
    ←mul_assoc formalY _ (constY _),←mul_assoc formalY _ (shares _ _ _),neighbourReading,mul_add]
  have q := ((t.mul (at_literal _ (tipShares (scaleB b) (direct s)))).add
    (inside_at hh h)).add (t.mul (zero_shares hh h))
  rw [add_zero] at q
  exact q

structure Paired (s t u v : Side) : Prop where
  trees : Match s t u v
  first : centreType s=centreType u
  second : centreType t=centreType v
  lit : 0<leaves s
  distinct : leaves s≠leaves t
  noS : positive s=0
  noT : positive t=0
  noU : positive u=0
  noV : positive v=0

lemma Paired.reading (e : Paired s t u v) (b : Kind) (hb : 0<b.1) (hh : 0<b.2) :
    residueAt b (centreType s)*neighbourReading b s+
    residueAt b (centreType t)*neighbourReading b t =
    residueAt b (centreType s)*neighbourReading b u+
    residueAt b (centreType t)*neighbourReading b v := by
  have k := all_edges_eq _ _ e.trees (scale_regular hb) (scaleY_ne b).1 (scaleY_ne b).2
  rw [allEdges,allEdges,e.first,e.second,add_left_inj] at k
  have x := (side_at hh e.noS e.trees.left).add (side_at hh e.noT e.trees.right)
  have y := (side_at hh e.noU e.trees.left').add (side_at hh e.noV e.trees.right')
  rw [←mul_add,k] at x
  rw [←mul_add,←e.first,←e.second] at y
  exact x.unique y

end D7.Quiet
