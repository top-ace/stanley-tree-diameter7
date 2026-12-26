import D7.CoreGain

/-! # A single isolated zero centre and either kind of opposite centre -/
noncomputable section
open PowerSeries
namespace D7.Seat
open Trunk Deck Machine Symbol Ordered

def opening (s : Side) := half model s
def shutSide (s : Side) := shut model.u model.y (opening s)
def cross (s t : Side) := both model (opening s) (opening t)
def all (s t : Side) := bright s+bright t
def freePart (s t : Side) := free model (all s t)

lemma opening_const (s : Side) : constantCoeff (opening s)=start s := by
  rw [opening,half,map_mul,bound_unit,mul_one]; rfl

lemma shut_const (s : Side) : constantCoeff (shutSide s)=G s := by
  rw [shutSide,constant_shut,opening_const]; rfl

lemma cross_const (s t : Side) : constantCoeff (cross s t)=G s*G t := by
  rw [cross,both,map_add,map_mul,map_mul,constantCoeff_X,zero_mul,add_zero]
  exact congrArg₂ (· * ·) (shut_const s) (shut_const t)

lemma open_iso {s : Side} (h : Isolated s) : opening s=bound model (bright s) := by
  rw [opening,RowRec.bare_half model s h.1,h.2]
  simp [RowRec.armProduct]

lemma shut_iso {s : Side} (h : Isolated s) : G s=0 := by
  rw [G,start_isolated h,Hub.psi,Hub.phi_one,mul_zero]

lemma linear_iso {s : Side} (h : Isolated s) :
    coeff 1 (shutSide s)=form (RowRec.buds s)+model.u := by
  rw [shutSide,open_iso h,shut_eq,map_add,Machine.read,FD.lift_coeff,
    RowRec.bound_linear model _ (fun a ha => (bright_valid _ a ha).1),
    mul_assoc,RowRec.first_X,map_mul,constantCoeff_C,
    ←coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,bound_unit,map_one,
    mul_one,LinearMap.toAddMonoidHom_coe,←RowRec.buds,RowRec.read_form model _ (RowRec.buds_pos s)]
  rfl

lemma through_edge {s : Side} (t : Side) (h : Isolated s) :
    constantCoeff (shut model.u model.y (edge model*opening s*opening t))=
      E t-model.u*G t := by
  rw [constant_shut,map_mul constantCoeff,map_mul constantCoeff,opening_const,opening_const,start_isolated h,mul_one,
    edge,constantCoeff_C,Hub.edgeVar,sub_mul,map_sub,Hub.scalar,E,G,ask,pow_one]

lemma first_cross {s : Side} (t : Side) (h : Isolated s) :
    At 1 (cross s t) (gain s t) := by
  constructor
  · rw [X_pow_dvd_iff]
    intro n hn
    rw [show n=0 by omega,coeff_zero_eq_constantCoeff,cross_const,shut_iso h,zero_mul]
  change coeff 1 (shutSide s*shutSide t+
    X*shut model.u model.y (edge model*opening s*opening t))=_
  rw [map_add,RowRec.first_mul,shut_const,shut_const,shut_iso h,zero_mul,zero_add,
    linear_iso h,RowRec.first_X,through_edge _ h,gain]
  ring

lemma free_const (s t : Side) : constantCoeff (freePart s t)=1 := free_unit model _

theorem exact_value {s t u v : Side} (m : Match s t u v) :
    freePart s t*cross s t=freePart u v*cross u v := Machine.identical model m

end D7.Seat
