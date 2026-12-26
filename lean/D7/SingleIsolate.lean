import D7.SingleAttach

/-! # The extra first variation when the only child of the lit centre is zero -/
noncomputable section
open DualNumber
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K]

lemma incremental_gap (A B C : DualNumber K) (s u d f : K) :
    (A*((B+C*increment d)*increment s)).snd - (A*((B+C*increment f)*increment u)).snd =
    A.fst*((B.fst+C.fst)*(s-u)+C.fst*(d-f)) := by
  simp only [DualNumber.snd_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.snd_add,increment_fst,increment_snd]
  ring

lemma correction (x y w b l d e p q : K)
    (hn : b+x*(y*w)≠0) (h : p = -(x*(y*w)/(b+x*(y*w)))*q) :
    (l*b*d+l*x*w*e)*p+l*x*w*e*q = l*b/(b+x*(y*w)) * (x*w*(e-y*d)*q) := by
  rw [h]
  simp only [div_eq_mul_inv]
  linear_combination -(l*x*w*e*q) * mul_inv_cancel₀ hn

variable (x y z a : K) {s t u v : Trunk.Side}

def ground (i : Fin 3) : K := if i=1 then y else 1

def ambient (s : Trunk.Side) (i : Fin 3) :=
  State.vertex (pin x) (pin y) (varyingG x y a) i * axis x y z a i s

def unselected (t : Trunk.Side) (i : Fin 3) :=
  pin (ground y i)*pin (parentBase y i) * zeroMass x y z a t 0

def selectedTerm (t : Trunk.Side) (i : Fin 3) :=
  pin (ground y i)*(if i=1 then varyingV x z else pin x)*pin (markerWeight y z t)*
    zeroMass x y z a t 1

def contribution (s t : Trunk.Side) (i : Fin 3) :=
  State.vertex (pin x) (pin y) (varyingG x y a) i * centreTerm x y z a s t i

lemma with_isolate (s t : Trunk.Side) (i : Fin 3) (j : band t=0) :
    contribution x y z a s t i = ambient x y z a s i *
      ((unselected x y z a t i + selectedTerm x y z a t i * increment (directSlope x z t)) *
      increment (slant x y z i s + slant x y z 0 t)) := by
  rcases State.states i with rfl|rfl|rfl <;>
    simp [contribution,ambient,centreTerm,unselected,selectedTerm,markedVector,
      State.transfer,j,changeAt,ground,parentBase] <;> ring

def isolateCoeff (s t : Trunk.Side) (i : Fin 3) :=
  (ambient x y z a s i).fst * (ground y i*parentBase y i/
    (parentBase y i+x*edgeWeight y z (centreType t)))

def isolateDelta (t v : Trunk.Side) :=
  x*markerWeight y z t * ((zeroMass x y z a t 1).fst-y*(zeroMass x y z a t 0).fst) *
    (directSlope x z t-directSlope x z v)

lemma Located.isolate_gap (reg : TransRegular x y z) (e : Located s t u v)
    (j : band t=0) (k : (zeroRows t).card=1) (i : Fin 3) :
    (contribution x y z a s t i).snd - (contribution x y z a u v i).snd =
    isolateCoeff x y z a s t i * isolateDelta x y z a t v := by
  have e₁ : ambient x y z a u i=ambient x y z a s i := by rw [ambient,ambient,e.axis_eq]
  have e₂ : unselected x y z a v i=unselected x y z a t i := by
    rw [unselected,unselected,e.zeroMass_eq]
  have e₃ : selectedTerm x y z a v i=selectedTerm x y z a t i := by
    rw [selectedTerm,selectedTerm,e.zeroMass_eq,e.marker_eq]
  have w : edgeWeight y z (centreType t)=y*markerWeight y z t := by
    rw [mark_degree,k,pow_one]
  have hn : parentBase y i + x*edgeWeight y z (centreType t)≠0 := by
    unfold parentBase
    split
    · exact reg.shifted _
    exact reg.ordinary _
  have q := e.solo_eq x y z j i
  rw [rootSlope,w] at q
  rw [w] at hn
  have f : (if i=1 then varyingV x z else pin x).fst=x := by split <;> simp [varyingV]
  rw [with_isolate x y z a s t i j,with_isolate x y z a u v i (e.band_eq.symm.trans j),
    e₁,e₂,e₃,incremental_gap,isolateCoeff,isolateDelta,w,mul_assoc (ambient x y z a s i).fst]
  simp only [unselected,selectedTerm,TrivSqZeroExt.fst_mul,f,pin_fst]
  exact congrArg ((ambient x y z a s i).fst * ·) (correction _ _ _ _ _ _ _ _ _ hn q)

lemma Located.isolate_zero (reg : TransRegular x y z) (e : Located s t u v)
    (j : band t=0) (k : (zeroRows t).card=1) (r : y+a=z*(1+a)) :
    (∑ i, isolateCoeff x y z a s t i) * isolateDelta x y z a t v=0 := by
  have h := transverse x y z a reg e.toOne e.toPrepared r
  rw [show reducedJoin x y z a s t=∑ i, contribution x y z a s t i from rfl,
    show reducedJoin x y z a u v=∑ i, contribution x y z a u v i from rfl,
    Fin.sum_univ_three,Fin.sum_univ_three] at h
  have p := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_add] at p
  rw [Finset.sum_mul]
  simp only [←e.isolate_gap x y z a reg j k,Fin.sum_univ_three]
  linear_combination p

end D7.Single
