import D7.StateRows

/-!
# Two-state specialization on the two pruned layers

At g = 0 the first two states close under transfer. We keep the
terminal factors explicit both for children and for centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z : K)

def terminalProd (x z : K) (c : Row) : K := (c.map fun j => 1+x*z^j).prod

def limbTerm (w : K) (b : Limb) : K :=
  terminalProd x z (row b) + w * y^(row b).card * z^Trunk.label b * terminalProd v z (row b)

def halfTerm (w : K) (s : Side) : K :=
  terminalProd w z (direct s) * ((children s).map (limbTerm x v y z w)).prod

lemma binary_tip (a : Star) :
    message x v y z 0 1 a 0 = (if a=0 then 1 else 1 + x*z^a.card) ∧
    message x v y z 0 1 a 1 = (if a=0 then z else y * (1+v*z^a.card)) := by
  let w : Vector3 K := fun i => (a.map fun _ => tip z i).prod
  have he : message x v y z 0 1 a = if a.card=0 then tip z else transfer x v y 0 w := rfl
  rw [he]
  by_cases ha : a=0
  · subst a
    simp [tip]
  simp [ha,transfer,w,tip,Multiset.map_const']
  ring

def lower (b : Limb) (i : Fin 3) : K := (b.map fun a : Trunk.Star => message x v y z 0 1 a i).prod
def upper (s : Side) (i : Fin 3) : K := (s.map fun b : Limb => message x v y z 0 2 b i).prod

lemma low_side (b : Limb) :
    lower x v y z b 0 = terminalProd x z (row b) ∧
    lower x v y z b 1 =
      y^(row b).card * z^Trunk.label b * terminalProd v z (row b) := by
  induction b using Multiset.induction_on with
  | empty => simp [lower,terminalProd,row,Trunk.label]
  | cons a b ih =>
    have e (i : Fin 3) : lower x v y z (a ::ₘ b) i =
        message x v y z 0 1 a i * lower x v y z b i := by
      simp [lower]
    rw [e,e,(binary_tip x v y z a).1,(binary_tip x v y z a).2,ih.1,ih.2]
    by_cases ha : a=0
    · subst a
      simp [row,Trunk.label,pow_succ]
      ring
    simp [row,Trunk.label,ha,Ne.symm ha,terminalProd,pow_succ]
    ring

lemma binary_limb {b : Limb} (hb : b ≠ 0) :
    message x v y z 0 2 b 0 = limbTerm x v y z x b ∧
    message x v y z 0 2 b 1 = y * limbTerm x v y z v b := by
  have he : message x v y z 0 2 b =
      if b.card=0 then tip z else transfer x v y 0 (lower x v y z b) := rfl
  rw [he,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]
  simp [transfer,(low_side x v y z b).1,(low_side x v y z b).2,limbTerm]
  constructor <;> ring

lemma halfTerm_zero (w : K) (s : Side) :
    halfTerm x v y z w (0 ::ₘ s) = halfTerm x v y z w s := by
  simp [halfTerm,direct,active,children,nil_row]

lemma halfTerm_branch (w : K) (s : Side) {b : Limb} (hb : b ≠ 0) :
    halfTerm x v y z w (b ::ₘ s) = limbTerm x v y z w b * halfTerm x v y z w s := by
  by_cases hr : row b=0
  · simp [halfTerm,direct,active,children,hb,hr,limbTerm,terminalProd,mul_assoc]
  simp [halfTerm,direct,active,children,hb,hr,mul_left_comm]

lemma binary_half (s : Side) :
    upper x v y z s 0 = halfTerm x v y z x s ∧
    upper x v y z s 1 =
      y^(active s).card * z^Trunk.leaves s * halfTerm x v y z v s := by
  induction s using Multiset.induction_on with
  | empty => simp [upper,halfTerm,terminalProd,direct,active,Trunk.leaves,children]
  | cons b s ih =>
    have e (i : Fin 3) : upper x v y z (b ::ₘ s) i =
        message x v y z 0 2 b i * upper x v y z s i := by
      simp [upper]
    rw [e,e,ih.1,ih.2]
    by_cases h : b=0
    · subst b
      have h0 : message x v y z 0 2 (0 : Limb) = tip z := rfl
      simp [h0,tip,halfTerm_zero,active,Trunk.leaves,pow_succ]
      ring
    rw [(binary_limb x v y z h).1,(binary_limb x v y z h).2,
      halfTerm_branch x v y z x s h,halfTerm_branch x v y z v s h]
    simp [active,Trunk.leaves,h,Ne.symm h,pow_succ]
    ring

def twoJoin (x v y a b c d : K) : K :=
  y * (a * (c+x*d) + x*b * (c+v*d))

theorem binary_core (s t : Side) :
    scaledCore (n:=2) x v y z 0 s t = twoJoin x v y
      (halfTerm x v y z x s) (y^(active s).card * z^Trunk.leaves s * halfTerm x v y z v s)
      (halfTerm x v y z x t) (y^(active t).card * z^Trunk.leaves t * halfTerm x v y z v t) := by
  change joined x v y 0 (upper x v y z s) (upper x v y z t) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,
    (binary_half x v y z s).1,(binary_half x v y z s).2,
    (binary_half x v y z t).1,(binary_half x v y z t).2]
  ring

end D7.State

