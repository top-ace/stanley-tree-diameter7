import D7.StateExponent

/-!
# Ordinary factors at v = x

Every positive child contributes its ordinary type factor. A centre
contributes this factor exactly when it has no zero children. The
remaining factor can be tested at a real zero of any one ordinary
type, using the strict sign estimates.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def ordinaryTypes (s : Side) : Multiset Kind :=
  (if zeroRows s = 0 then {centreType s} else 0) + (positive s).map childType

def affected (s : Side) : Multiset Kind :=
  if zeroRows s = 0 then 0 else {centreType s}

lemma type_split (s : Side) :
    ordinaryTypes s + affected s = {centreType s} + (positive s).map childType := by
  by_cases h : zeroRows s = 0 <;> simp [ordinaryTypes,affected,h,add_comm]

lemma positive_interior {s t : Side} (h : bothLit s t) :
    (inner s t).filter (fun p => p.2 ≠ 0) =
      ordinaryTypes s + ordinaryTypes t + (affected s + affected t) := by
  have hf {v : Side} (hv : Trunk.leaves v ≠ 0) :
      (({centreType v} : Multiset Kind).filter fun k => k.2 ≠ 0) = {centreType v} :=
    Multiset.filter_eq_self.mpr (by simp [centreType,hv])
  rw [inner,centres,allChildren,Multiset.map_add,Multiset.filter_add,Multiset.filter_add,
    Multiset.filter_add,hf h.1,hf h.2,positive_types,positive_types,
    add_add_add_comm (ordinaryTypes s),type_split,type_split]
  ac_rfl

lemma ordinary_positive {s : Side} (hs : Alive s) (hh : Trunk.leaves s ≠ 0)
    {p : Kind} (hp : p ∈ ordinaryTypes s) : 0 < p.1 ∧ 0 < p.2 := by
  rw [ordinaryTypes,Multiset.mem_add] at hp
  rcases hp with hp|hp
  · split at hp
    · rw [Multiset.mem_singleton] at hp
      subst p
      exact ⟨centre_positive hs,Nat.pos_of_ne_zero hh⟩
    simp at hp
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
  have h := positive_size ha
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp ha
  exact ⟨h,Nat.pos_of_ne_zero (Multiset.mem_filter.mp hl).2⟩

variable {K : Type} [CommRing K] (x y z g : K)

def typeFactor (p : Kind) := 1+x*y^p.1*z^p.2
def typeProduct (l : Multiset Kind) := (l.map (typeFactor x y z)).prod
def litTerminals (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map fun a => terminalProd x z a.2).prod

def restValue (s : Side) :=
  litTerminals x z s * (if zeroRows s = 0 then 1 else headValue x y z g s)

lemma lit_decomp (s : Side) :
    terminalProd x z (direct s) * ((positive s).map (litTerm x x y z x)).prod =
      typeProduct x y z ((positive s).map childType) * litTerminals x z s := by
  have e : litTerm x x y z x =
      fun a => typeFactor x y z (childType a) * terminalProd x z a.2 := by
    funext a
    rw [litTerm,typeFactor,childType]
    dsimp
    ring
  rw [e,Multiset.prod_map_mul,typeProduct,Multiset.map_map,litTerminals]
  simp only [Function.comp_def]
  ring

lemma head_singleton {s : Side} (hs : zeroRows s=0) :
    headValue x y z g s = typeFactor x y z (centreType s) := by
  have hw : widths s=0 := by simp [widths,hs]
  have he : effective s = Trunk.degree s := by
    rw [effective,direct_total,hw,Multiset.card_zero]; omega
  simp [headValue,hs,typeFactor,centreType,he,Trunk.degree]

lemma typeProduct_add (l k : Multiset Kind) :
    typeProduct x y z (l+k) = typeProduct x y z l * typeProduct x y z k := by
  simp [typeProduct]

lemma state_decomp (s : Side) :
    leftState x x y z g s + x * rightState x x y z g s =
      typeProduct x y z (ordinaryTypes s) * restValue x y z g s := by
  have e : leftState x x y z g s + x * rightState x x y z g s =
      typeProduct x y z ((positive s).map childType) * litTerminals x z s *
      headValue x y z g s := by
    rw [leftState,rightState,ordinaryTerm,ordinaryTerm,lit_decomp,headValue]
    ring
  rw [e,ordinaryTypes,restValue]
  by_cases h : zeroRows s=0
  · rw [ite_eq_left h,ite_eq_left h,head_singleton x y z g h,typeProduct_add]
    simp [typeProduct]
    ring
  rw [ite_eq_right h,ite_eq_right h,zero_add,mul_assoc]

end D7.State

