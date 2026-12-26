import D7.SingleAttached

/-! # The lit centre as a marked member of the near type list -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

structure Free (s t u v : Trunk.Side) : Prop extends One s t u v, Prepared s t u v where
  free : zeroRows t=0

variable {s t u v : Trunk.Side}

lemma Free.symm (e : Free s t u v) : Free u v s t :=
  ⟨e.toOne.symm,e.toPrepared.symm,e.other.symm.trans e.free⟩

lemma Free.present (e : Free s t u v) : band t≠0 := by
  intro h
  have a := band_card t
  rw [e.free,h,Multiset.card_zero,zero_add] at a
  exact e.trees.right (Multiset.card_eq_zero.mp a.symm)

lemma Free.located (e : Free s t u v) (h : centreType t=centreType v) : Located s t u v :=
  ⟨e.toOne,e.toPrepared,h⟩

variable {K : Type} [Field K] (x y z a : K)

def markedBase (s t : Trunk.Side) (i : Fin 3) :=
  (ambient x y z a s i * parentTerm x y z i (centreType t)).fst

def markedSlope (s t : Trunk.Side) (i : Fin 3) :=
  edgeSlope x y z i (innerTable s t) + slant x y z 0 t +
    rootSlope x y z i (centreType t)*changeAt x y z (band t)

lemma Prepared.base_eq (e : Prepared s t u v) (i : Fin 3) :
    ambient x y z a s i * parentTerm x y z i (centreType t) =
    ambient x y z a u i * parentTerm x y z i (centreType v) := by
  have h := congrArg (fun l => (Multiset.map (parentTerm x y z i) l).prod) e.front_eq
  simp only [front,Multiset.map_cons,Multiset.prod_cons] at h
  rw [ambient,ambient,axis,axis,e.dark]
  linear_combination State.vertex (pin x) (pin y) (varyingG x y a) i *
    ((zeroRows u).map (zeroTransit x y z a i)).prod * h

lemma free_term (reg : TransRegular x y z) (s : Trunk.Side) (h : zeroRows t=0) (i : Fin 3) :
    contribution x y z a s t i =
      ambient x y z a s i * parentTerm x y z i (centreType t) *
        increment (markedSlope x y z s t i) := by
  have w : markerWeight y z t=edgeWeight y z (centreType t) := by
    rw [mark_degree,h,Multiset.card_zero,pow_zero,one_mul]
  have he : markedVector x y z a t =
      ![1,pin (edgeWeight y z (centreType t))*
        increment (directSlope x z t+changeAt x y z (band t)),0] := by
    simp [markedVector,zeroMass,h,w]
  rw [contribution,centreTerm,he,parent_increment x y z a reg,ambient,markedSlope,innerTable,
    edgeSlope_add,attached_slope,mul_add,increment_add,increment_add,increment_add,
    increment_add,increment_add]
  unfold slant sideTable
  ring

theorem Free.marked_identity (reg : TransRegular x y z) (r : y+a=z*(1+a)) (e : Free s t u v) :
    ∑ i, markedBase x y z a s t i*(markedSlope x y z s t i-markedSlope x y z u v i)=0 := by
  have h := transverse x y z a reg e.toOne e.toPrepared r
  change ∑ i, contribution x y z a s t i=∑ i, contribution x y z a u v i at h
  simp only [free_term x y z a reg s e.free,free_term x y z a reg u e.symm.free,
    ←e.base_eq x y z a,Fin.sum_univ_three] at h
  have k := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,increment_snd,increment_fst] at k
  rw [Fin.sum_univ_three]
  unfold markedBase
  linear_combination k

end D7.Single
