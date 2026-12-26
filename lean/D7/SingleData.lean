import D7.CoreOne
import D7.ZeroEdgeInputs

/-! # Comparison data with precisely one zero centre -/
noncomputable section
namespace D7.Single
open Trunk

structure One (s t u v : Side) : Prop where
  trees : Match s t u v
  bare : leaves s=0
  lit : leaves t≠0
  bare' : leaves u=0
  lit' : leaves v≠0

structure Prepared (s t u v : Side) : Prop where
  dark : zeroRows s=zeroRows u
  other : zeroRows t=zeroRows v
  tips : direct s=direct u
  near : centreType t ::ₘ Zero.childKinds s = centreType v ::ₘ Zero.childKinds u
  far : Zero.childKinds t = Zero.childKinds v
  head : zeroRows t≠0 → centreType t=centreType v

variable {s t u v : Side}

lemma One.symm (e : One s t u v) : One u v s t := ⟨e.trees.symm,e.bare',e.lit',e.bare,e.lit⟩

lemma Prepared.symm (e : Prepared s t u v) : Prepared u v s t :=
  ⟨e.dark.symm,e.other.symm,e.tips.symm,e.near.symm,e.far.symm,
    fun h => (e.head (e.other.symm ▸ h)).symm⟩

end D7.Single
