import D7.StateTransverse

/-!
# Endpoint degrees and leaf labels for a wholly positive core

The encoded edge score is obtained using the transverse variation
at v=x. Formal specialization to dual numbers is justified by first
moving in an ordinary polynomial ring.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {x z : ℚ} (m : ℕ) {s t u w : Side}

def fullMass (x z : ℚ) (m : ℕ) (s : Side) :=
  (1+x*z^encodeType m (centreType s)) * sideMass x z m s

lemma shifted_input (hx : 0 < x) (hz : 0 < z) {L R : Jet}
    (h : weightedPair z m s L R x) (r : ℚ) :
    L + flow x r * R =
      flow (fullMass x z m s)
        (edgeSum x z (encodedSide m s) + chance x z (encodeType m (centreType s)) * r) := by
  have hn : 1+x*z^encodeType m (centreType s) ≠ 0 := by positivity
  rw [h.1,h.2,flow_mul,←mul_assoc x,
    show r+(firstCost x z m s+secondCost x z m s) =
      firstCost x z m s+(secondCost x z m s+r) by ring,flow_add _ _ _ _ hn,
    fullMass,encoded_cost,chance]
  congr 1
  ring

lemma shifted_join (hx : 0 < x) (hz : 0 < z) {L R P Q : Jet}
    (h : weightedPair z m s L R x) (k : weightedPair z m t P Q x) :
    twoJoin (fixed x) (flow x 1) (fixed (z^m)) L R P Q =
      flow (z^m*(fullMass x z m s * fullMass x z m t))
        (edgeSum x z (encodedEdges m s t)) := by
  have p := shifted_input m hx hz k 0
  rw [←show fixed x = flow x 0 from rfl,mul_zero,add_zero] at p
  have q := shifted_input m hx hz k 1
  rw [mul_one] at q
  have e : fixed x * R *
      flow (fullMass x z m t)
        (edgeSum x z (encodedSide m t) + chance x z (encodeType m (centreType t))) =
      flow x (chance x z (encodeType m (centreType t))) * R *
        flow (fullMass x z m t) (edgeSum x z (encodedSide m t)) := by
    rw [mul_comm (fixed x),mul_comm (flow x _),mul_assoc,mul_assoc R,fixed,
      flow_mul,flow_mul,zero_add,add_comm]
  rw [twoJoin,p,q,e,←add_mul,shifted_input m hx hz h,fixed,flow_mul,flow_mul,zero_add,
    encodedEdges,edgeSum_cons,edgeSum_add]
  congr 1
  ring

lemma shifted_core (hx : 0 < x) (hz : 0 < z) (hs : freeSide s) (ht : freeSide t) (g : Jet) :
    ∃ v : ℚ, 0 < v ∧
      scaledCore (n:=2) (fixed x) (flow x 1) (fixed (z^m)) (fixed z) g s t =
        flow v (edgeSum x z (encodedEdges m s t)) := by
  rw [positive_centres _ _ _ _ _ hs.1 ht.1]
  have e (r : Side) : 0 < fullMass x z m r :=
    mul_pos (by positivity) (side_pos m hx hz _)
  exact ⟨_,mul_pos (pow_pos hz _) (mul_pos (e s) (e t)),
    shifted_join m hx hz (free_shift m hx hz hs g) (free_shift m hx hz ht g)⟩

def transverse : Uni →+* Jet :=
  eval₂RingHom (TrivSqZeroExt.inlHom ℚ ℚ) tick

lemma transverse_C (q : ℚ) : transverse (C q) = fixed q := by
  change eval₂ _ _ _ = _
  rw [eval₂_C]
  apply TrivSqZeroExt.ext
  · rfl
  rw [fixed_snd]; rfl

lemma transverse_v (q : ℚ) : transverse (C q * (1+X)) = flow q 1 := by
  have e : transverse X = tick := eval₂_X _ _
  rw [_root_.map_mul,_root_.map_add,_root_.map_one,e,transverse_C]
  apply TrivSqZeroExt.ext
  · simp [fixed_fst,tick_fst,flow_fst]
  simp only [DualNumber.snd_mul,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_one,
    tick_snd,fixed_snd,fixed_fst,flow_snd,zero_mul,zero_add,add_zero]

lemma encoded_variation (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) (hx : 0 < x) (hz : 0 < z) (hn : z ≠ 1) :
    edgeSum x z (encodedEdges m s t) = edgeSum x z (encodedEdges m u w) := by
  let v := C x * (1+X)
  let g := (C (z^m)*(1+v)-C z*(1+C x))*C ((z-1)⁻¹)
  have he : C (z^m)*(1+v)+g = C z*(1+C x+g) := by
    have h := congrArg (C : ℚ →+* Uni) (mul_inv_cancel₀ (sub_ne_zero.mpr hn))
    rw [map_mul,map_sub,map_one] at h
    unfold g
    linear_combination -(C (z^m)*(1+v)-C z*(1+C x))*h
  have eq := congrArg transverse (e.core _ _ _ _ _ he)
  unfold v at eq
  rw [map_scaledCore transverse _ _ _ _ g (n:=2) s t,
    map_scaledCore transverse _ _ _ _ g (n:=2) u w,transverse_C,transverse_C,transverse_C,
    transverse_v] at eq
  obtain ⟨p,hp,a⟩ := shifted_core m hx hz hs ht (transverse g)
  obtain ⟨q,_,b⟩ := shifted_core m hx hz hu hw (transverse g)
  rw [a,b] at eq
  exact flow_inj hp eq

end D7.State

