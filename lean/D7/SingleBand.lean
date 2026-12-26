import D7.SinglePlaced

/-! # The ordinary product over the positive children of the marked centre -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

def band (s : Trunk.Side) := (positive s).map childType
def front (s t : Trunk.Side) := centreType t ::ₘ neighbours s
def innerTable (s t : Trunk.Side) := sideTable s + attached t

variable {s t u v : Trunk.Side}

lemma Prepared.band_eq (p : Prepared s t u v) : band t=band v := by
  have h := p.far
  rw [child_kinds_split,child_kinds_split,widths,widths,p.other] at h
  exact add_left_cancel h

lemma Prepared.front_eq (p : Prepared s t u v) : front s t=front u v := by
  have h := p.near
  rw [child_kinds_split,child_kinds_split,widths,widths,p.dark] at h
  rw [←Multiset.singleton_add,←Multiset.singleton_add] at h
  rw [add_left_comm,add_left_comm ({centreType v}:Multiset Kind)] at h
  rw [front,front,neighbours_parts,neighbours_parts,p.tips,←Multiset.singleton_add,
    ←Multiset.singleton_add,add_left_comm,add_left_comm ({centreType v}:Multiset Kind),
    add_left_cancel h]

lemma band_card (s : Trunk.Side) :
    (zeroRows s).card+(band s).card=(children s).card := by
  have h := congrArg Multiset.card (split_children s)
  simpa [band,childData] using h

lemma degree_parts (s : Trunk.Side) :
    degree s=(neighbours s).card+(zeroRows s).card := by
  have h := band_card s
  rw [degree_eq,neighbours_parts,Multiset.card_add,Multiset.card_map,←band,h.symm]
  omega

variable {K : Type} [Field K] (x y z : K)
def rootMass (k : Kind) := 1+x*edgeWeight y z k
def rootChange (k : Kind) := (z-1)*edgeWeight y z k/rootMass x y z k
def mass (l : Multiset Kind) := (l.map (rootMass x y z)).prod
def changeAt (l : Multiset Kind) := (l.map (rootChange x y z)).sum

lemma mass_tips (s : Trunk.Side) :
    pin (mass x y z (neighbours s)) =
      terminalAxis x z (direct s) * pin (mass x y z (band s)) := by
  simp [mass,neighbours_parts,band,map_multiset_prod,terminalAxis,State.terminalProd,
    Function.comp_def,tipType,rootMass,edgeWeight]

lemma change_tips (s : Trunk.Side) : changeAt x y z (neighbours s) =
    form (tipSlope x z) (direct s) + changeAt x y z (band s) := by
  simp [changeAt,neighbours_parts,band,Function.comp_def,tipType,rootChange,rootMass,
    edgeWeight,form]
  rfl

lemma parent_one (reg : TransRegular x y z) (k : Kind) :
    parentTerm x y z 1 k =
      pin y * pin (rootMass x y z k) * increment (rootChange x y z k) := by
  have he := reg.ordinary k
  apply TrivSqZeroExt.ext
  · simp [parentTerm,varyingV,rootMass]
  simp [parentTerm,varyingV,rootMass,rootChange,mul_assoc,mul_div_cancel₀ _ he]

lemma parents_one (reg : TransRegular x y z) (l : Multiset Kind) :
    (l.map (parentTerm x y z 1)).prod =
      pin (y^l.card) * pin (mass x y z l) * increment (changeAt x y z l) := by
  induction l using Multiset.induction_on with
  | empty => simp [mass,changeAt]
  | cons k l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,parent_one x y z reg,ih]
    simp only [Multiset.card_cons,pow_succ,mass,changeAt,Multiset.map_cons,Multiset.sum_cons,
      Multiset.prod_cons,increment_add,map_mul]
    ring

lemma parents_zero (l : Multiset Kind) :
    (l.map (parentTerm x y z 0)).prod = pin (mass x y z l) := by
  simp [mass,rootMass,map_multiset_prod,Function.comp_def]
  rfl

end D7.Single
