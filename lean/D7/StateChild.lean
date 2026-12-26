import D7.StateTerminal

/-!
# Exact child messages to a positive centre

To avoid division by y, the state-1 branch of a zero child keeps
the incidence factor y inside the sum, while the corresponding
factor of a positive child is collected at its centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

def starProd (x y z : K) (c : Row) := (c.map fun j => y+x*z^j).prod

def litTerm (w : K) (a : Tag) :=
  terminalProd x z a.2 + w*y^a.2.card*z^a.1 * terminalProd v z a.2

def darkTerm (k w : K) (c : Row) :=
  k * (terminalProd x z c + w*y^c.card * terminalProd v z c) + g * starProd x y z c

def ordinaryTerm (k w : K) (s : Side) :=
  terminalProd w z (direct s) *
  ((positive s).map (litTerm x v y z w)).prod *
  ((zeroRows s).map (darkTerm x v y z g k w)).prod

def effective (s : Side) := (direct s).card + (positive s).card

def lowThree (b : Limb) (i : Fin 3) :=
  (b.map fun a : Trunk.Star => message x v y z g 1 a i).prod
def upperThree (s : Side) (i : Fin 3) :=
  (s.map fun b : Limb => message x v y z g 2 b i).prod

lemma three_tip (a : Trunk.Star) :
    message x v y z g 1 a 0 = (if a=0 then 1 else 1 + x*z^a.card) ∧
    message x v y z g 1 a 1 = (if a=0 then z else y * (1+v*z^a.card)) ∧
    message x v y z g 1 a 2 = (if a=0 then 0 else y+x*z^a.card) := by
  let w : Vector3 K := fun i => (a.map fun _ => tip z i).prod
  have he : message x v y z g 1 a = if a.card=0 then tip z else transfer x v y g w := rfl
  rw [he]
  by_cases ha : a=0
  · subst a
    simp [tip]
  have hh : a.card ≠ 0 := mt Multiset.card_eq_zero.mp ha
  simp [ha,transfer,w,tip,Multiset.map_const',zero_pow hh]
  ring

lemma three_below (b : Limb) :
    lowThree x v y z g b 0 = terminalProd x z (row b) ∧
    lowThree x v y z g b 1 = y^(row b).card*z^Trunk.label b * terminalProd v z (row b) ∧
    lowThree x v y z g b 2 = (0:K)^Trunk.label b * starProd x y z (row b) := by
  induction b using Multiset.induction_on with
  | empty => simp [lowThree,terminalProd,starProd,row,Trunk.label]
  | cons a b ih =>
    have e (i : Fin 3) : lowThree x v y z g (a ::ₘ b) i =
        message x v y z g 1 a i * lowThree x v y z g b i := by simp [lowThree]
    obtain ⟨h0,h1,h2⟩ := three_tip x v y z g a
    rw [e,e,e,h0,h1,h2,ih.1,ih.2.1,ih.2.2]
    by_cases ha : a=0
    · subst a
      simp [row,Trunk.label,pow_succ]
      ring
    simp [row,Trunk.label,ha,Ne.symm ha,terminalProd,starProd,pow_succ]
    constructor <;> ring

lemma three_limb {b : Limb} (hb : b ≠ 0) :
    message x v y z g 2 b = transfer x v y g (lowThree x v y z g b) := by
  have he : message x v y z g 2 b =
      if b.card=0 then tip z else transfer x v y g (lowThree x v y z g b) := rfl
  rw [he,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]

lemma lit_limb {b : Limb} (hl : Trunk.label b ≠ 0) :
    message x v y z g 2 b 0 = litTerm x v y z x (tag b) ∧
    message x v y z g 2 b 1 = y * litTerm x v y z v (tag b) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hb]
  simp [transfer,a,c,d,zero_pow hl,litTerm,tag]
  constructor <;> ring

lemma dark_limb {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) :
    message x v y z g 2 b 0 = darkTerm x v y z g 1 x (row b) ∧
    message x v y z g 2 b 1 = darkTerm x v y z g y v (row b) := by
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hb]
  simp [transfer,a,c,d,hl,darkTerm]
  constructor <;> ring

end D7.State

