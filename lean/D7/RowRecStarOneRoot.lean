import D7.RowRecStarOne

/-!
# Exact factors at equal ordinary variables

The lit head and its zero children form one term in the product
over the positive neighbours. When it has no zero children it
can be included without specifying which marked type belongs to it.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves zeroRows direct positive centreType childType)
open State (terminalProd starProd effective darkTerm litTerm thirdChild)

variable {K : Type} [CommRing K] (x y z g k : K) {s t u v : Trunk.Side}

def rootEntry (a : Trunk.Kind) := k + x*y^a.1*z^a.2

def rootSet (s : Trunk.Side) := (((positive s).map childType).map (rootEntry x y z k)).prod

def darkSet (t : Trunk.Side) :=
  ((zeroRows t).map (darkTerm x x y z g k x)).prod

def headSet (t : Trunk.Side) :=
  k*darkSet x y z g 1 t + x*y^effective t*z^leaves t*darkSet x y z g y t

def jointSet (s t : Trunk.Side) := rootSet x y z k s * headSet x y z g k t

def fixedSet (s t : Trunk.Side) := terminalProd x z (outerTips s t) * rootSet x y z 1 t

lemma joint_empty (s : Trunk.Side) (ht : zeroRows t=0) :
    jointSet x y z g k s t=((starInner s t).map (rootEntry x y z k)).prod := by
  have d : degree t=effective t := by rw [star_effective,ht,Multiset.card_zero,add_zero]
  rw [jointSet,headSet,starInner,Multiset.map_cons,Multiset.prod_cons,rootEntry,
    show (centreType t).1=degree t from rfl,show (centreType t).2=leaves t from rfl,d]
  simp [darkSet,ht,rootSet,mul_comm]

lemma OneSpoke.joint (e : OneSpoke s t u v) : jointSet x y z g k s t=jointSet x y z g k u v := by
  by_cases ht : zeroRows t=0
  · rw [joint_empty _ _ _ _ _ s ht,joint_empty _ _ _ _ _ u (e.no_other ht),e.inner_first]
  have same := e.inner_first
  rw [starInner,starInner,e.mark ht] at same
  have ce := (Multiset.cons_inj_right _).mp same
  have d := e.head_degree ht
  rw [star_effective,star_effective,e.other_count] at d
  simp only [jointSet,headSet,rootSet,ce,add_right_cancel d,
    show leaves t=leaves v from congrArg Prod.snd (e.mark ht),darkSet,e.other]

lemma OneSpoke.fixed (e : OneSpoke s t u v) : fixedSet x y z s t=fixedSet x y z u v := by
  rw [fixedSet,fixedSet,e.outer,rootSet,rootSet,e.inner_last]

lemma terminal_add (c d : Row) :
    terminalProd x z (c+d)=terminalProd x z c * terminalProd x z d := by
  simp [terminalProd]

lemma star_add (c d : Row) : starProd x y z (c+d)=starProd x y z c * starProd x y z d := by
  simp [starProd]

lemma terminal_rows (L : Multiset Trunk.Tag) :
    (L.map (fun a => terminalProd x z a.2)).prod=terminalProd x z (L.map Prod.snd).sum := by
  induction L using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons a L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,Multiset.sum_cons,terminal_add]

lemma root_ordinary (s : Trunk.Side) :
    ((positive s).map (litTerm x x y z x)).prod =
      rootSet x y z 1 s * terminalProd x z (lowerTips s) := by
  have h : litTerm x x y z x = fun a =>
      rootEntry x y z 1 (childType a) * terminalProd x z a.2 := by
    funext a;rw [litTerm,rootEntry,add_mul,one_mul];rfl
  rw [h,Multiset.prod_map_mul,terminal_rows,rootSet,Multiset.map_map];rfl

lemma root_third (s : Trunk.Side) :
    ((positive s).map (thirdChild x x y z)).prod =
      rootSet x y z y s * terminalProd x z (lowerTips s) := by
  have h : thirdChild x x y z = fun a =>
      rootEntry x y z y (childType a) * terminalProd x z a.2 := by
    funext a;rw [thirdChild,rootEntry,add_mul];rfl
  rw [h,Multiset.prod_map_mul,terminal_rows,rootSet,Multiset.map_map];rfl

end D7.RowRec
