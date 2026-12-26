import D7.SingleEndpoints

/-! # The remaining path has a single terminal at the unmarked near vertex -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

lemma Narrow.left_band (e : Narrow s t u v j) : band s={centreType v} := by
  have h := e.near
  rw [band_eq_kinds e.empty,band_eq_kinds e.swap.empty] at h
  have a : centreType v∈centreType t ::ₘ band s := by rw [h];simp
  obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp (thin_parts e.path.1 e.trees.left e.empty).2
  have g := (Multiset.mem_cons.mp a).resolve_left (Ne.symm e.different)
  rw [hk,Multiset.mem_singleton] at g
  rw [hk,g]

lemma unpadded {p : Tag} (h : positive s={p}) (f : zeroRows s=0) (d : direct s=0) :
    terminals s=p.2 := by
  rw [terminals,d,zero_add,tips_eq,←split_children,h,f,Multiset.map_zero,zero_add,
    Multiset.map_singleton,Multiset.sum_singleton]

lemma Narrow.near_row (e : Narrow s t u v j) :
    ∃ l : ℕ, terminals s={l} ∧
      edgePoly (innerTable s t)=X*C (formalZ^leaves v*formalZ^l) := by
  obtain ⟨c,h,d,k⟩ := single_side e.left_band
  obtain ⟨l,rfl⟩ := Multiset.card_eq_one.mp (d.trans e.types.2)
  have f := (thin_parts e.path.1 e.trees.left e.empty).1
  have g := (thin_parts e.types.1 e.trees.right e.free).1
  refine ⟨l,unpadded h e.empty f,?_⟩
  rw [innerTable,attached,g,Multiset.map_zero,add_zero,k,edge_single,
    show (centreType v).1=1 from e.types.2,show (centreType v).2=leaves v from rfl]
  simp [labelSum]

lemma Narrow.far_row (e : Narrow s t u v j) :
    edgePoly (sideTable t)=X^j.1*C (formalZ^j.2*labelSum formalZ (terminals t)) := by
  obtain ⟨c,h,_,k⟩ := single_side e.sole
  have g := (thin_parts e.types.1 e.trees.right e.free).1
  rw [unpadded h e.free g,k,edge_single]

lemma Narrow.label_change (e : Narrow s t u v j) :
    labelSum formalZ (terminals t)-labelSum formalZ (terminals v) =
      formalZ^leaves v-formalZ^leaves t := by
  have q := (e.forced (A:=formalZ^j.2*labelSum formalZ (terminals t)-
    formalZ^j.2*labelSum formalZ (terminals v)) (by
      rw [farChange,e.far_row,e.swap.far_row,map_sub,mul_sub])).2.1
  apply mul_left_cancel₀ (pow_ne_zero j.2 (show formalZ≠0 from varY_ne _))
  unfold exchangeCoeff at q
  linear_combination q

end D7.Single
