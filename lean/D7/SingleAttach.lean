import D7.SingleAt
import D7.ZeroSoloLayout

/-! # Accounting for the attached row of the marked centre -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

lemma mark_degree (t : Trunk.Side) :
    edgeWeight y z (centreType t)=y^(zeroRows t).card*markerWeight y z t := by
  change y^(Trunk.degree t)*z^(leaves t)=_
  rw [degree_parts,add_comm,pow_add,markerWeight,mul_assoc]

lemma attached_slope (t : Trunk.Side) (i : Fin 3) :
    edgeSlope x y z i (attached t)=rootSlope x y z i (centreType t)*directSlope x z t := by
  rw [attached,edgeSlope,Multiset.map_map,directSlope,form,←Multiset.sum_map_mul_left]
  rfl

lemma no_band {t : Trunk.Side} (h : band t=0) : sideTable t=0 := by
  have e : positive t=0 := by simpa [band] using h
  rw [sideTable,bright_edges,e]
  simp [Deck.edges]

lemma Located.marker_eq (e : Located s t u v) : markerWeight y z t=markerWeight y z v := by
  have hd : Trunk.degree t=Trunk.degree v := congrArg Prod.fst e.mark
  rw [degree_parts,degree_parts,e.other] at hd
  rw [markerWeight,markerWeight,e.leaves_eq,add_right_cancel hd]

lemma Located.slope_eq (e : Located s t u v) (i : Fin 3) :
    slant x y z i s + (rootSlope x y z i (centreType t)*directSlope x z t + slant x y z i t) =
    slant x y z i u + (rootSlope x y z i (centreType t)*directSlope x z v + slant x y z i v) := by
  have h := congrArg (edgeSlope x y z i) e.table
  simp only [edgeSlope_add,attached_slope,e.mark] at h
  rw [e.mark]
  exact h

lemma Located.axis_eq (e : Located s t u v) (i : Fin 3) :
    axis x y z a i s=axis x y z a i u := by rw [axis,axis,e.first,e.dark]

lemma Located.zeroMass_eq (e : Located s t u v) (i : Fin 3) :
    zeroMass x y z a t i=zeroMass x y z a v i := by rw [zeroMass,zeroMass,e.other]

lemma Located.solo_eq (e : Located s t u v) (j : band t=0) (i : Fin 3) :
    (slant x y z i s+slant x y z 0 t)-(slant x y z i u+slant x y z 0 v) =
    -(rootSlope x y z i (centreType t))*(directSlope x z t-directSlope x z v) := by
  have f (i : Fin 3) {b : Trunk.Side} (h : band b=0) : slant x y z i b=0 := by
    change edgeSlope x y z i (sideTable b)=0
    simp [no_band h,edgeSlope]
  have k := e.slope_eq x y z i
  simp only [f _ j,f _ (e.band_eq.symm.trans j)] at k ⊢
  linear_combination k

end D7.Single
