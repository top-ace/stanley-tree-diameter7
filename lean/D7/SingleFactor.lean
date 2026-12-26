import D7.SingleBand

/-! # Removing the common terminal product and the unselected child factors -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] (x y z a : K)

def markerWeight (t : Trunk.Side) := y^(neighbours t).card*z^leaves t
def zeroMass (t : Trunk.Side) (i : Fin 3) :=
  ((zeroRows t).map (zeroTransit x y z a i)).prod
def directSlope (t : Trunk.Side) := form (tipSlope x z) (direct t)
def markedVector (t : Trunk.Side) : State.Vector3 (DualNumber K) :=
  ![zeroMass x y z a t 0,
    pin (markerWeight y z t) * zeroMass x y z a t 1 *
      increment (directSlope x z t + changeAt x y z (band t)),0]
def litFactor (t : Trunk.Side) :=
  terminalAxis x z (direct t + brightLabels t) * pin (mass x y z (band t))

lemma factor_markedVector (reg : TransRegular x y z) {t : Trunk.Side} (h : leaves t≠0) :
    transit x y z a t = fun j => (litFactor x y z t * increment (slant x y z 0 t)) *
      markedVector x y z a t j := by
  funext j
  rcases State.states j with rfl|rfl|rfl
  · rw [full_transit x y z a reg,axis,parents_zero,mass_tips]
    simp [State.tip,litFactor,markedVector,zeroMass,terminalAxis_add]
    ring
  · rw [full_transit x y z a reg,axis,parents_one x y z reg,mass_tips,change_tips,slant_one]
    simp [State.tip,litFactor,markedVector,zeroMass,terminalAxis_add,markerWeight,directSlope]
    ring
  simp [third_vanish x y z a h,markedVector]

def centreTerm (s t : Trunk.Side) (i : Fin 3) :=
  axis x y z a i s * State.transfer (pin x) (varyingV x z) (pin y) (varyingG x y a)
    (markedVector x y z a t) i * increment (slant x y z i s + slant x y z 0 t)

def reducedJoin (s t : Trunk.Side) :=
  ∑ i, State.vertex (pin x) (pin y) (varyingG x y a) i * centreTerm x y z a s t i

def commonFactor (s t : Trunk.Side) :=
  terminalAxis x z (brightLabels s) * litFactor x y z t

lemma factor_joined (reg : TransRegular x y z) {s t : Trunk.Side} (h : leaves s=0) (k : leaves t≠0) :
    State.joined (pin x) (varyingV x z) (pin y) (varyingG x y a)
      (transit x y z a s) (transit x y z a t)=commonFactor x y z s t * reducedJoin x y z a s t := by
  rw [State.joined,factor_markedVector x y z a reg k,reducedJoin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transit_formula x y z a reg h,State.transfer_scale,commonFactor,centreTerm,increment_add]
  ring

lemma terminal_axis_ne (reg : TransRegular x y z) (c : Trunk.Row) :
    (terminalAxis x z c).fst≠0 := by
  have he : terminalAxis x z c=pin (State.terminalProd x z c) := by
    simp [terminalAxis,State.terminalProd,map_multiset_prod]
  rw [he,pin_fst]
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨i,_,f⟩ := Multiset.mem_map.mp h
  exact reg.tips i f

lemma commonFactor_ne (reg : TransRegular x y z) (s t : Trunk.Side) :
    (commonFactor x y z s t).fst≠0 := by
  rw [commonFactor,litFactor,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul,pin_fst]
  refine mul_ne_zero (terminal_axis_ne x y z reg _) (mul_ne_zero (terminal_axis_ne x y z reg _) ?_)
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨k,_,f⟩ := Multiset.mem_map.mp h
  exact reg.ordinary k f

lemma cancel_jet {b c d : DualNumber K} (h : b.fst≠0) (e : b*c=b*d) : c=d := by
  have p : TrivSqZeroExt.fst c=TrivSqZeroExt.fst d := mul_left_cancel₀ h (congrArg TrivSqZeroExt.fst e : b.fst*c.fst=b.fst*d.fst)
  have q := congrArg TrivSqZeroExt.snd e
  rw [DualNumber.snd_mul,DualNumber.snd_mul,p] at q
  exact TrivSqZeroExt.ext p (mul_left_cancel₀ h (add_right_cancel q))

lemma transverse {s t u v : Trunk.Side} (reg : TransRegular x y z)
    (o : One s t u v) (p : Prepared s t u v) (r : y+a=z*(1+a)) :
    reducedJoin x y z a s t=reducedJoin x y z a u v := by
  have he : commonFactor x y z s t=commonFactor x y z u v := by
    simp only [commonFactor,litFactor,←mul_assoc,←terminalAxis_add,p.labels o,p.band_eq]
  have h := transit_core x y z a o.trees r
  rw [factor_joined x y z a reg o.bare o.lit,factor_joined x y z a reg o.bare' o.lit',he] at h
  exact cancel_jet (commonFactor_ne x y z reg u v) h

end D7.Single
