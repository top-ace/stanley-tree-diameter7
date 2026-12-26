import D7.StateBareRead

/-!
# A homogeneous comparison with the second state left free

Let r=1/Y, b=rX and a=rg. The unselected and selected half-tree
contributions have the same clearing exponent. At r=0 one obtains
a three-term expression, with the two variables b and V still
available for the size filter.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [CommRing K] (r b z v a : K)

def ground (r b z : K) (c : Row) := (c.map fun i => r + b*z^i).prod

def shadeL (c : Row) :=
  r*ground r b z c + b*terminalProd v z c + a*terminalProd b z c
def shadeR (c : Row) :=
  ground r b z c + v*terminalProd v z c + a*terminalProd b z c
def shineL (j : Tag) :=
  r*ground r b z j.2 + b*z^j.1*terminalProd v z j.2
def shineR (j : Tag) :=
  ground r b z j.2 + v*z^j.1*terminalProd v z j.2

def levelL (s : Side) := ground r b z (direct s) *
  ((positive s).map (shineL r b z v)).prod * ((zeroRows s).map (shadeL r b z v a)).prod
def levelR (s : Side) := z^Trunk.leaves s * terminalProd v z (direct s) *
  ((positive s).map (shineR r b z v)).prod * ((zeroRows s).map (shadeR r b z v a)).prod

def levelJoin (s t : Side) := r * levelL r b z v a s * levelL r b z v a t +
  b * (levelL r b z v a s * levelR r b z v a t +
    levelR r b z v a s * levelL r b z v a t +
    v*levelR r b z v a s*levelR r b z v a t)

variable (x y g : K) (e : r*y=1)

lemma ground_clear (c : Row) :
    r^c.card * terminalProd x z c = ground r (r*x) z c := by
  induction c using Multiset.induction_on with
  | empty => simp [ground,terminalProd]
  | cons i c ih =>
    simp only [ground,terminalProd,Multiset.map_cons,Multiset.prod_cons,
      Multiset.card_cons,pow_succ] at *
    rw [←ih]
    ring

include e in
lemma shineL_clear (j : Tag) :
    r^(j.2.card+1) * litTerm x v y z x j = shineL r (r*x) z v j := by
  have h : r^j.2.card*y^j.2.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shineL,litTerm,←ground_clear,pow_succ]
  linear_combination r*x*z^j.1*terminalProd v z j.2*h

include e in
lemma shineR_clear (j : Tag) :
    r^j.2.card * litTerm x v y z v j = shineR r (r*x) z v j := by
  have h : r^j.2.card*y^j.2.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shineR,litTerm,←ground_clear]
  linear_combination v*z^j.1*terminalProd v z j.2*h

include e in
lemma shadeL_clear (c : Row) :
    r^(c.card+1) * darkTerm x v y z g 1 x c = shadeL r (r*x) z v (r*g) c := by
  have h : r^c.card*y^c.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shadeL,darkTerm,←ground_clear,mul_comm r x,←star_reverse x z r y e,pow_succ]
  linear_combination r*x*terminalProd v z c*h

include e in
lemma shadeR_clear (c : Row) :
    r^(c.card+1) * darkTerm x v y z g y v c = shadeR r (r*x) z v (r*g) c := by
  have h : r^c.card*y^c.card=1 := by rw [←mul_pow,e,one_pow]
  rw [shadeR,darkTerm,←ground_clear,mul_comm r x,←star_reverse x z r y e,pow_succ]
  linear_combination r^c.card*terminalProd x z c*e +
    v*terminalProd v z c*(r^c.card*y^c.card*e+h)

include e in
lemma levelL_clear (s : Side) :
    r^exponent s * leftState x v y z g s = levelL r (r*x) z v (r*g) s := by
  rw [levelL,←ground_clear,←funext (shineL_clear r z v x y e),
    ←funext (shadeL_clear r z v x y g e),Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,leftState,ordinaryTerm,exponent,effective,
    Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,smul_eq_mul,mul_one,
    lightCount,pow_add,pow_add,pow_add,pow_add]
  ring

include e in
lemma levelR_clear (s : Side) :
    r^exponent s * rightState x v y z g s = levelR r (r*x) z v (r*g) s := by
  have h : r^effective s*y^effective s=1 := by rw [←mul_pow,e,one_pow]
  rw [levelR,←funext (shineR_clear r z v x y e),
    ←funext (shadeR_clear r z v x y g e),Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,rightState,ordinaryTerm,exponent,
    lightCount,pow_add,pow_add]
  rw [mul_assoc _ (r^effective s),←mul_assoc (r^effective s),←mul_assoc (r^effective s),h]
  ring

include e in
lemma levelJoin_clear {s t : Side} (h : bothLit s t) :
    r^(exponent s+exponent t+2) * scaledCore (n:=2) x v y z g s t =
      levelJoin r (r*x) z v (r*g) s t := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,levelJoin,←levelL_clear r z v x y g e,
    ←levelL_clear r z v x y g e,←levelR_clear r z v x y g e,←levelR_clear r z v x y g e]
  rw [pow_add,pow_add,pow_two,mul_assoc _ (r*r),←mul_assoc (r*r),mul_assoc r r y,e]
  ring

end D7.State
