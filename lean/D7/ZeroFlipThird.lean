import D7.ZeroFreeRecover
import D7.StateSingle

/-!
# Reversing the third state at two zero centres

With r = 1/Y the third-state entry needs one fewer power of r
for each positive child, while a direct terminal still costs one.
The reversed product is polynomial in r.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z r y g : K)

def darkThird (c : Row) :=
  (y + x*y^c.card) * terminalProd x z c - (y+x) * starProd x y z c

def topLit (p : Tag) := (r^(p.2.card-1) + x*z^p.1) * terminalProd x z p.2

def topDark (c : Row) :=
  (r^c.card+x*r) * terminalProd x z c - (1+r*x) * terminalProd (x*r) z c

def reversedThird (s : Trunk.Side) :=
  terminalProd (x*r) z (direct s) * ((positive s).map (topLit x z r)).prod *
    ((zeroRows s).map (topDark x z r)).prod

def thirdCost (s : Trunk.Side) := (lightCount s + dimCount s) + (direct s).card

lemma cost_exponent (s : Trunk.Side) :
    thirdCost s + (positive s).card = exponent s := by
  rw [thirdCost,exponent,effective,add_assoc]

lemma dark_third_message {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) :
    message x x y z g 2 b 2 = darkThird x z y (row b) := by
  obtain ⟨a,c,d⟩ := three_below x x y z g b
  rw [three_limb _ _ _ _ _ hb]
  simp [transfer,a,c,d,hl,darkThird]
  ring

lemma third_formula {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    upperThree x x y z g s 2 =
      starProd x y z (direct s) * ((positive s).map (thirdChild x x y z)).prod *
        ((zeroRows s).map (darkThird x z y)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [upperThree,starProd,direct,active,positive,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [Trunk.leaves] at hs
    have hs' : Trunk.leaves s = 0 := by simpa [Trunk.leaves,hb,Ne.symm hb] using hs
    rw [upper_cons,ih hs']
    by_cases hl : Trunk.label b = 0
    · have hr : row b ≠ 0 := by
        intro e
        apply hb
        rw [simple_eq e,hl,Multiset.replicate_zero]
      rw [dark_third_message x z y g hb hl]
      simp [direct,active,positive,zeroRows,children,hb,hl,hr]
      ring
    rw [third_message _ _ _ _ _ hl]
    by_cases hr : row b=0 <;>
      simp [direct,active,positive,zeroRows,children,hb,hl,hr,thirdChild,tag,starProd,terminalProd] <;>
      ring

variable (hr : r*y=1)

include hr in
lemma reverse_third_lit {p : Tag} (hp : 0 < p.2.card) :
    r^p.2.card * thirdChild x x y z p = topLit x z r p := by
  have k : r^p.2.card*y^p.2.card=1 := by rw [← mul_pow,hr,one_pow]
  have l : r^p.2.card*y=r^(p.2.card-1) := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hp,pow_succ]
    rw [mul_assoc,hr,mul_one]
  rw [thirdChild,topLit]
  linear_combination terminalProd x z p.2 * l + x*z^p.1*terminalProd x z p.2 * k

include hr in
lemma reverse_third_dark (c : Row) :
    r^(c.card+1) * darkThird x z y c = topDark x z r c := by
  have k : r^c.card*y^c.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [darkThird,topDark,pow_succ,←star_reverse x z r y hr]
  linear_combination (r^c.card*terminalProd x z c-r^c.card*starProd x y z c)*hr +
    x*r*terminalProd x z c*k

include hr in
lemma third_reverse {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    r^thirdCost s * upperThree x x y z g s 2 = reversedThird x z r s := by
  have h : (positive s).map (topLit x z r) =
      (positive s).map fun p => r^p.2.card * thirdChild x x y z p := by
    exact Multiset.map_congr rfl (fun _ hp => (reverse_third_lit x z r y hr (positive_size hp)).symm)
  have k := funext (reverse_third_dark x z r y hr)
  rw [third_formula x z y g hs,reversedThird,h,← k,Multiset.prod_map_mul,
    Multiset.prod_map_mul,product_powers,product_powers,dim_sum,
    ← star_reverse x z r y hr,thirdCost,lightCount,pow_add,pow_add]
  ring

lemma third_empty {s : Trunk.Side} (h : positive s=0) :
    reversedThird x z 0 s = (-1:K)^(zeroRows s).card := by
  have e : (zeroRows s).map (topDark x z 0) = (zeroRows s).map (fun _ => (-1:K)) := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [topDark,zero_pow (zero_size hc).ne',terminalProd,Multiset.map_const']
  simp [reversedThird,e,h,terminalProd,Multiset.map_const']

end D7.Zero
