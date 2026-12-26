import D7.SingleDiagonal

/-! # The conditional product with the edge to the sole positive child -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)
variable {s t u v : Trunk.Side} {j : Tag}

def bundle (s t : Trunk.Side) (j : Tag) :=
  linkedLeg y z r (marked t) (entry j) * ((nodes s).map (leg y z r)).prod

def coefficientMass (s t : Trunk.Side) (j : Tag) :=
  ((network s t).map (massAt y z)).prod * massAt y z (entry j)

def coefficientSlope (s t : Trunk.Side) (j : Tag) :=
  linearTotal y z r (network s t) + firstExtra y z (centreType t) (entry j)

def commonSecond (s t : Trunk.Side) (j : Tag) :=
  diagonal y z r (network s t) + secondExtra y z r (centreType t) (entry j)

def signal (s t : Trunk.Side) (j : Tag) :=
  squares y z (network s t) + linkedCorrection y z (marked t) (entry j)

lemma Linked.coefficients (e : Linked s t u v j) (h : regularEdge y z) :
    TwoTerms (bundle y z r s t j) (coefficientMass y z s t j) (coefficientSlope y z r s t j)
      (commonSecond y z r s t j+(y-z)^2*signal y z s t j) := by
  have a := two_terms_prod (p:=leg y z r) (b:=massAt y z) (l:=firstAt y z r) (q:=secondAt y z r)
    (nodes s) (fun p hp => leg_moment y z r h (nodes_ok _ _ hp))
  have b := link_moment y z r h (mark_ok e.trees.right) e.ok
  have c := second_formula y z r (network s t)
  rw [network,Multiset.map_cons,Multiset.sum_cons] at c
  unfold bundle
  convert b.mul a using 1
  · rw [coefficientMass,network,Multiset.map_cons,Multiset.prod_cons]
    ring
  · rw [coefficientSlope,←linear_formula,network,Multiset.map_cons,Multiset.sum_cons]
    rw [show (marked t).1=centreType t from rfl]
    ring
  rw [commonSecond,signal,show (marked t).1=centreType t from rfl]
  unfold network
  linear_combination -c

lemma Linked.mass_ne (e : Linked s t u v j) (h : regularEdge y z) :
    coefficientMass y z s t j≠0 := by
  apply mul_ne_zero _ (massAt_ne y z h e.ok)
  apply Multiset.prod_ne_zero
  intro hm
  obtain ⟨p,hp,f⟩ := Multiset.mem_map.mp hm
  exact massAt_ne y z h (network_ok s e.trees.right p hp) f

lemma Linked.mass_eq (e : Linked s t u v j) :
    coefficientMass y z s t j=coefficientMass y z u v j := by
  rw [coefficientMass,coefficientMass,e.product_eq]

lemma Linked.slope_eq (e : Linked s t u v j) :
    coefficientSlope y z r s t j=coefficientSlope y z r u v j := by
  rw [coefficientSlope,coefficientSlope,e.first_eq,e.identify]

lemma Linked.common_eq (e : Linked s t u v j) :
    commonSecond y z r s t j=commonSecond y z r u v j := by
  rw [commonSecond,commonSecond,e.diagonal_eq,e.identify]

end D7.Single
