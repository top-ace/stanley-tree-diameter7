import D7.RowRecFrame

/-!
# The first correction from equality of the original cut data

The order-zero and order-one selections from the positive pool suffice
to cancel the free factor. Direct neighbors are retained in the open
term; their contribution will vanish only after the specialization.
-/

noncomputable section
open PowerSeries
namespace D7.RowRec
open Trunk (zeroRows leaves)

variable {R : Type} [CommRing R] {M : Machine.Model R} {F : Frame R}

lemma Realizes.open_eq (h : Realizes M F) (s : Trunk.Side) (hs : leaves s=0) :
    firstOpen F (zeroRows s) (buds s) =
      Polynomial.C F.d*coeff 1 (Machine.half M s) := by
  rw [firstOpen,h.replaced _ (valid_rows s),h.sameX,h.term_eq,form_scalar,half_first M s hs]
  ring

lemma Realizes.close_eq (h : Realizes M F) (s : Trunk.Side) (hs : leaves s=0) :
    firstClosed F (zeroRows s) (buds s) =
      F.d*coeff 1 (Machine.shut M.u M.y (Machine.half M s)) := by
  rw [firstClosed,h.open_eq s hs,h.sameY,h.sameX,h.sameU,Hub.scalar,
    Machine.shut_eq,map_add,first_mul,map_mul,constantCoeff_X,zero_mul,zero_mul,
    zero_add,first_X,constantCoeff_C,←coeff_zero_eq_constantCoeff,coeff_map,
    coeff_zero_eq_constantCoeff,half_start M s hs,Machine.read,FD.lift_coeff,LinearMap.toAddMonoidHom_coe]
  ring

lemma Realizes.whole_eq (h : Realizes M F) (s t : Trunk.Side) (hs : leaves s=0)
    (ht : leaves t=0) :
    whole F (zeroRows s) (zeroRows t) (buds s) (buds t)=
      F.d*coeff 1 (Machine.both M (Machine.half M s) (Machine.half M t)) := by
  rw [whole,h.close_eq s hs,h.close_eq t ht,h.sameY,h.sameX,h.sameU,Machine.both,
    map_add,first_mul,Machine.constant_shut,Machine.constant_shut,first_X,
    Machine.constant_shut,map_mul constantCoeff,map_mul constantCoeff,Machine.edge,constantCoeff_C,
    half_start M s hs,half_start M t ht]
  ring

def brightPair (s t : Trunk.Side) := Deck.bright s+Deck.bright t

structure CentralData (s t u v : Trunk.Side) : Prop where
  matchTrees : Trunk.Match s t u v
  left : leaves s=0
  right : leaves t=0
  third : leaves u=0
  fourth : leaves v=0
  initial : Deck.Below 2 (brightPair s t) (brightPair u v)

variable {s t u v : Trunk.Side}

theorem CentralData.coeff_one [IsDomain R] [CharZero R] (e : CentralData s t u v)
    (M : Machine.Model R) :
    coeff 1 (Machine.both M (Machine.half M s) (Machine.half M t))=
      coeff 1 (Machine.both M (Machine.half M u) (Machine.half M v)) := by
  have he := Machine.identical M e.matchTrees
  have h₀ := congrArg constantCoeff he
  have h₁ := congrArg (coeff 1) he
  rw [Machine.value,Machine.value,map_mul,map_mul,Machine.free_unit,Machine.free_unit,
    one_mul,one_mul] at h₀
  have hf := X_pow_dvd_iff.mp (Machine.free_first M e.initial).1 1 (by decide)
  rw [map_sub,sub_eq_zero,brightPair,brightPair] at hf
  rw [Machine.value,Machine.value,first_mul,first_mul,Machine.free_unit,Machine.free_unit,
    one_mul,one_mul,hf,h₀,add_right_cancel_iff] at h₁
  exact h₁

theorem CentralData.correction [IsDomain R] [CharZero R] (e : CentralData s t u v)
    (h : Realizes M F) :
    whole F (zeroRows s) (zeroRows t) (buds s) (buds t)=
      whole F (zeroRows u) (zeroRows v) (buds u) (buds v) := by
  rw [h.whole_eq s t e.left e.right,h.whole_eq u v e.third e.fourth,e.coeff_one M]

end D7.RowRec
