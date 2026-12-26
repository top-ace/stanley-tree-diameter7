import D7.SingleBundle

/-! # The two-state identity on a line through the independent vertex point -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

variable {K : Type} [Field K] (y z r : K)
variable {s t u v : Trunk.Side} {j : Tag}

lemma binary_product (s : Trunk.Side) :
    State.halfTerm (line y) (line z) (C y) (C z) (line r) s =
    rowPoly r z (direct s) * ((nodes s).map (leg y z r)).prod := by
  rw [State.halfTerm,rowPoly,nodes,childData,Multiset.map_map,Multiset.map_map]
  refine congrArg (_ * ·) (congrArg Multiset.prod (Multiset.map_congr rfl ?_))
  intro b _
  simp only [State.limbTerm,Function.comp_apply,leg,entry,childType,tag,edgeWeight,rowPoly,
    map_mul,map_pow,mul_assoc]

lemma binary_mark (h : childData t={j}) :
    State.halfTerm (line y) (line z) (C y) (C z) (line y) t +
      line r*C (edgeWeight y z (centreType t))*
        State.halfTerm (line y) (line z) (C y) (C z) (line z) t =
    linkedLeg y z r (marked t) (entry j) := by
  rw [binary_product,binary_product,nodes,h,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.prod_singleton,Multiset.prod_singleton]
  rfl

def conditioned (s t : Trunk.Side) (j : Tag) :=
  rowPoly r z (direct s)*bundle y z r s t j

def binaryTotal (s t : Trunk.Side) (j : Tag) :=
  conditioned y z y s t j + line y*C (edgeWeight y z (centreType s))*conditioned y z z s t j

lemma weight_image (s : Trunk.Side) :
    (C y)^ (active s).card*(C z)^leaves s = C (edgeWeight y z (centreType s)) := by
  rw [edgeWeight,map_mul,map_pow,map_pow]
  rfl

lemma binary_expand (s : Trunk.Side) (h : childData t={j}) :
    State.scaledCore (n:=2) (line y) (line z) (C y) (C z) 0 s t =
    C y*binaryTotal y z s t j := by
  rw [State.binary_core,State.twoJoin,weight_image,weight_image,
    ←mul_assoc (line y) (C (edgeWeight y z (centreType t))),
    ←mul_assoc (line z) (C (edgeWeight y z (centreType t))),
    binary_mark y z y h,binary_mark y z z h,binary_product,binary_product,
    binaryTotal,conditioned,conditioned,bundle,bundle]
  ring

theorem Linked.binary (e : Linked s t u v j) (hy : y≠0) :
    binaryTotal y z s t j=binaryTotal y z u v j := by
  have p := e.trees.core (line y) (line z) (C y) (C z) 0 (by rw [line,line];simp;ring)
  rw [binary_expand y z s e.child,binary_expand y z u e.otherChild] at p
  exact mul_left_cancel₀ (C_ne_zero.mpr hy) p

end D7.Single
