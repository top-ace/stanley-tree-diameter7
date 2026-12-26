import D7.RowRecStarOneAt

/-!
# The boundary value x=-1, y=g=0

The lit head cannot contribute to the selected entry at this point.
If its effective degree is zero then it has an isolated zero child,
which kills the selected entry instead.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree zeroRows positive direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (LabelField formalZ)

variable {K : Type} [Field K] (z : K) {s t u v : Trunk.Side}

def isoTerminals (t : Trunk.Side) := ((zeroRows t).map (terminalProd (-1) z)).prod

lemma roots_origin (s : Trunk.Side) : rootSet (-1) 0 z 1 s=1 := by
  apply Multiset.prod_eq_one
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hb
  simp [rootEntry,Trunk.childType,zero_pow (State.positive_size hj).ne']

lemma dark_origin (t : Trunk.Side) (k : K) :
    darkSet (-1) 0 z 0 k t=k^(zeroRows t).card*isoTerminals z t := by
  have w : (zeroRows t).map (darkTerm (-1) (-1) 0 z 0 k (-1)) =
      (zeroRows t).map fun c => k*terminalProd (-1) z c := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [darkTerm,zero_pow (D7.Zero.zero_row_positive hc).ne']
  rw [darkSet,w,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,isoTerminals]

lemma head_origin (ht : Trunk.children t≠0) (k : K) :
    headSet (-1) 0 z 0 k t=k*isoTerminals z t := by
  have h : degree t≠0 := (Trunk.centre_positive ht).ne'
  rw [star_effective] at h
  rw [headSet,dark_origin,dark_origin,one_pow,one_mul]
  by_cases e : effective t=0
  · rw [zero_pow (show (zeroRows t).card≠0 by omega),zero_mul,mul_zero,add_zero]
  rw [zero_pow e,mul_zero,zero_mul,zero_mul,add_zero]

lemma mixed_origin (hs : effective s≠0) (ht : Trunk.children t≠0) :
    edgeMixed (-1) 0 z 0 s t =
      isoTerminals z t * (terminalProd (-1) z (direct s)*starProd (-1) 0 z (oneRow s)) := by
  rw [edgeMixed,jointSet,jointSet,head_origin _ ht,head_origin _ ht,roots_origin,zero_pow hs]
  ring

lemma iso_ne (t : Trunk.Side) : isoTerminals formalZ t≠0 := by
  rw [isoTerminals,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨c,hc,e⟩ := Multiset.mem_map.mp h
  obtain ⟨i,hi,q⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp e)
  rw [neg_one_mul,←sub_eq_add_neg] at q
  exact formal_powers i ((State.valid_zero hc).2 i hi) (sub_eq_zero.mp q).symm

end D7.RowRec
