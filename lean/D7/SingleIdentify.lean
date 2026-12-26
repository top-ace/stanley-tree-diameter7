import D7.SinglePath

/-! # Identification of the lit centre in the near list -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

theorem Narrow.impossible (e : Narrow s t u v j) : False := by
  obtain ⟨l,hl,h⟩ := e.near_row
  obtain ⟨m,hm,g⟩ := e.swap.near_row
  have k := congrArg (labelSum formalZ) e.trees.tips
  rw [label_sum_add,label_sum_add,hl,hm] at k
  have eq : ({l,leaves v}:Trunk.Row)={m,leaves t} := by
    apply label_injective
    simp [labelSum] at k ⊢
    have d := e.label_change
    unfold labelSum at d
    linear_combination k-d
  have ne : leaves t≠leaves v := by
    intro p
    exact e.different (Prod.ext (e.types.1.trans e.types.2.symm) p)
  have f : leaves t∈({l,leaves v}:Trunk.Row) := by rw [eq];simp
  have b : leaves v∈({m,leaves t}:Trunk.Row) := by rw [←eq];simp
  have a : leaves t=l := by simpa [ne] using f
  have c : leaves v=m := by simpa [Ne.symm ne] using b
  exact e.path.2 (by rw [nearChange,h,g,←a,←c,mul_comm (formalZ^leaves v),sub_self])

theorem Free.identify (e : Free s t u v) : centreType t=centreType v := by
  by_contra n
  obtain ⟨_,_,j,hj⟩ := e.narrow n
  exact Narrow.impossible ⟨e,n,hj⟩

theorem Free.placed (e : Free s t u v) : Located s t u v := e.located e.identify

theorem Free.branching (e : Free s t u v) (w : 2≤(children t).card) :
    allChildren s t=allChildren u v := e.placed.wide_recover w

end D7.Single
