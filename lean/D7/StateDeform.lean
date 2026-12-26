import D7.StatePositive

/-!
# The exact deformation at two positive centres

Factor out one power of T at every terminal whose parent is positive.
A zero child remains inside the product, with both of its parent-state
contributions having the same constant term.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ)

def shiftG : ℚ[X] := C (y*b) - C a * (1+X)

lemma shift_rule : C y * (1+pulse b) + shiftG a b y =
    (1+X) * (1+pulse a+shiftG a b y) := by
  simp only [pulse,shiftG,map_mul]
  ring

def litCount (s : Side) :=
  (direct s).card + ((positive s).map fun p => p.2.card).sum

def darkCount (s : Side) := ((zeroRows s).map Multiset.card).sum

def litPulse (w : ℚ) (p : Tag) : ℚ[X] :=
  shrunk a p.2 + pulse w * (C y)^p.2.card * (1+X)^p.1 * shrunk b p.2

def darkPulse (k w : ℚ) (c : Row) :=
  darkTerm (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) (C k) (pulse w) c

def darkProduct (k w : ℚ) (s : Side) :=
  ((zeroRows s).map (darkPulse a b y k w)).prod

def reducedTerm (k w : ℚ) (s : Side) :=
  shrunk w (direct s) * ((positive s).map (litPulse a b y w)).prod * darkProduct a b y k w s

def unselected (s : Side) := reducedTerm a b y 1 a s
def selected (s : Side) :=
  (C y)^effective s * (1+X)^Trunk.leaves s * reducedTerm a b y y b s
def centrePulse (w : ℚ) (s : Side) := unselected a b y s + pulse w * selected a b y s
def treePulse (s t : Side) :=
  centrePulse a b y a s * unselected a b y t +
    pulse a * centrePulse a b y b s * selected a b y t

def deformation (s t : Side) :=
  scaledCore (n:=2) (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s t

lemma lit_reduce (w : ℚ) (p : Tag) :
    litTerm (pulse a) (pulse b) (C y) (1+X) (pulse w) p = X^p.2.card * litPulse a b y w p := by
  rw [litTerm,shrink,shrink,litPulse]
  ring

lemma term_reduce (k w : ℚ) (s : Side) :
    ordinaryTerm (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) (C k) (pulse w) s =
      X^litCount s * reducedTerm a b y k w s := by
  rw [ordinaryTerm,shrink,funext (lit_reduce a b y w),Multiset.prod_map_mul,product_powers,
    reducedTerm,darkProduct,litCount,pow_add]
  unfold darkPulse
  ring

lemma unselected_reduce (s : Side) :
    leftState (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s =
      X^litCount s * unselected a b y s := by
  simpa only [leftState,map_one,unselected] using term_reduce a b y 1 a s

lemma selected_reduce (s : Side) :
    rightState (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s =
      X^litCount s * selected a b y s := by
  rw [rightState,term_reduce,selected]
  ring

theorem deformation_factor {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    deformation a b y s t =
      X^(litCount s + litCount t) * (C y * treePulse a b y s t) := by
  rw [deformation,positive_centres _ _ _ _ _ hs ht,unselected_reduce,unselected_reduce,
    selected_reduce,selected_reduce,twoJoin,treePulse,centrePulse,centrePulse,pow_add]
  ring

theorem deformation_eq {s t u w : Side} (m : Match s t u w) :
    deformation a b y s t = deformation a b y u w :=
  m.core _ _ _ _ _ (shift_rule a b y)

end D7.State

