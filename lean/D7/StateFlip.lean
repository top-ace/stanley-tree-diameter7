import D7.StateIrreducible

/-!
# Reversing the variable y at v = x

The common powers can be read directly from the number of children
and the terminal count. At the origin of the reversed coordinate,
a centre with positive effective degree retains just its selected
state. This separates all zero child rows in a single product.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x z a r : K)

def flippedLit (x z r : K) (j : Tag) :=
  (r^j.2.card + x*z^j.1) * terminalProd x z j.2

def flippedDark (k : K) (c : Row) :=
  k*(r^c.card+x) * terminalProd x z c + a*terminalProd (x*r) z c

def flippedBase (x z r : K) (s : Side) :=
  terminalProd x z (direct s) * ((positive s).map (flippedLit x z r)).prod

def flipped (s : Side) :=
  flippedBase x z r s *
    (r^effective s * ((zeroRows s).map (flippedDark x z a r r)).prod +
      x * z^Trunk.leaves s * ((zeroRows s).map (flippedDark x z a r 1)).prod)

def dimCount (s : Side) := darkCount s + (zeroRows s).card
def lightCount (s : Side) := ((positive s).map fun j => j.2.card).sum
def exponent (s : Side) := (lightCount s + dimCount s) + effective s

lemma exponent_eq (s : Side) : exponent s = (terminals s).card + (children s).card := by
  rw [exponent,lightCount,dimCount,effective,terminal_card_parts,litCount,
    zero_child_count,dark_total,zero_widths]
  omega

lemma exponent_total {s t u w : Side} (m : Match s t u w) :
    exponent s + exponent t = exponent u + exponent w := by
  have h := congrArg Multiset.card m.tips
  rw [Multiset.card_add,Multiset.card_add] at h
  have he := m.count
  simp only [allChildren,childData,Multiset.card_add,Multiset.card_map] at he
  rw [exponent_eq,exponent_eq,exponent_eq,exponent_eq]
  omega

variable (y g : K) (hr : r*y=1)

include hr in
lemma star_reverse (c : Row) :
    r^c.card * starProd x y z c = terminalProd (x*r) z c := by
  induction c using Multiset.induction_on with
  | empty => simp [starProd,terminalProd]
  | cons i c ih =>
    simp only [starProd,terminalProd,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      pow_succ] at ih ⊢
    rw [←ih]
    linear_combination r^c.card * (c.map fun j => y+x*z^j).prod * hr

include hr in
lemma lit_reverse (j : Tag) :
    r^j.2.card * litTerm x x y z x j = flippedLit x z r j := by
  have h : r^j.2.card * y^j.2.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [litTerm,flippedLit]
  linear_combination x*z^j.1 * terminalProd x z j.2 * h

include hr in
lemma dark_reverse (k : K) (c : Row) :
    r^(c.card+1) * darkTerm x x y z g k x c = flippedDark x z (r*g) r (r*k) c := by
  have h : r^c.card * y^c.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [darkTerm,flippedDark,pow_succ,←star_reverse x z r y hr]
  linear_combination r*k*x * terminalProd x z c * h

lemma dim_sum (s : Side) : ((zeroRows s).map fun c => c.card+1).sum = dimCount s := by
  rw [Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,dimCount,darkCount]
  simp

include hr in
lemma term_reverse (s : Side) (k : K) :
    r^(lightCount s + dimCount s) * ordinaryTerm x x y z g k x s =
      flippedBase x z r s * ((zeroRows s).map (flippedDark x z (r*g) r (r*k))).prod := by
  have e := funext (lit_reverse x z r y hr)
  have f := funext (dark_reverse x z r y g hr k)
  rw [ordinaryTerm,flippedBase,←e,←f,Multiset.prod_map_mul,Multiset.prod_map_mul,
    product_powers,product_powers,dim_sum,pow_add,lightCount]
  ring

include hr in
lemma side_reverse (s : Side) :
    r^exponent s * (leftState x x y z g s + x*rightState x x y z g s) =
      flipped x z (r*g) r s := by
  have e := term_reverse x z r y g hr s 1
  have f := term_reverse x z r y g hr s y
  rw [mul_one] at e
  rw [hr] at f
  have h : r^effective s * y^effective s = 1 := by rw [←mul_pow,hr,one_pow]
  rw [exponent,pow_add,leftState,rightState,flipped]
  linear_combination r^effective s * e + x*z^Trunk.leaves s*f +
    x*z^Trunk.leaves s * r^(lightCount s + dimCount s) * ordinaryTerm x x y z g y x s * h

end D7.State

