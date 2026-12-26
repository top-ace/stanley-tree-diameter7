import D7.StateTraceShade

/-!
# The two positive branch scores

The score common to every recorded packet is independent of its
original-leaf label. Changing the parent state adds a multiple of
the selected share. This keeps the unknown incidence information
in a single sum of products of shares.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def strip (j : Tag) : Tag := (j.2.card,j.2)
def mainPacket (s : Side) : Tag := (effective s,direct s)
def shiftCost (a : ℚ) (p : Tag) :=
  score (needleRow (south a) p.2) + signedShare a p *
    (score (needleRow (north a) p.2) - south a - score (needleRow (south a) p.2))
def traceChild (a : ℚ) (j : Tag) :=
  shiftCost a (strip j) + signedShare a (strip j)*j.1

def childCost (a : ℚ) (s : Side) := ((positive s).map (traceChild a)).sum
def childShare (a : ℚ) (s : Side) := ((positive s).map (signedShare a ∘ strip)).sum
def childBase (a : ℚ) (s : Side) := ((positive s).map (normalized a ∘ strip)).prod
def backCost (a : ℚ) (s : Side) := ((zeroRows s).map (shadeLow a)).sum
def backBase (a : ℚ) (s : Side) := ((zeroRows s).map fun _ => shadeBase a).prod

variable {a : ℚ} {j : Tag}

lemma normalized_eq (a : ℚ) (p : Tag) :
    normalized a p = Frow a p.2 + (-1)*2^p.1*Grow a p.2 := rfl

lemma trace_child (ha : a < 0) (w : Jet) (hj : 0 < j.2.card) :
    Scored (testLit (south a) (north a) w j) (normalized a (strip j))
      (traceChild a j + (south a-w)*signedShare a (strip j)) := by
  have g := (((scored_needle w).mul (scored_two j.2.card)).mul
    (scored_pow j.1)).mul (north_scored ha j.2)
  rw [mul_one] at g
  have m := (south_scored ha j.2).mix g
    (normalized_unit ha (p:=strip j) hj) (share_eq (p:=strip j) hj a)
  unfold traceChild shiftCost strip normalized testLit
  unfold strip at m
  convert m using 1; ring

lemma multiset_map_mul_sum {ι : Type} {R : Type} [CommRing R] (f : ι → R)
    (l : Multiset ι) (w : R) :
    (l.map (fun j => w*f j)).sum = w*(l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,mul_add]

lemma child_trace (ha : a < 0) (w : Jet) (s : Side) :
    Scored ((positive s).map (testLit (south a) (north a) w)).prod (childBase a s)
      (childCost a s + (south a-w)*childShare a s) := by
  have g := scored_prod (positive s) (testLit (south a) (north a) w)
    (normalized a ∘ strip) (fun j => traceChild a j + (south a-w)*signedShare a (strip j))
    (fun _ hj => trace_child ha w (positive_size hj))
  rw [Multiset.sum_map_add,multiset_map_mul_sum (fun j => signedShare a (strip j))] at g
  exact g

lemma dark_low (ha : a < 0) (s : Side) :
    Scored ((zeroRows s).map (shade a 1 (south a))).prod (backBase a s) (backCost a s) :=
  scored_prod _ _ (fun _ => shadeBase a) (shadeLow a)
    (fun _ hc => shade_scored ha 1 (south a) (zero_size hc))

lemma dark_high (ha : a < 0) (s : Side) :
    Scored ((zeroRows s).map (shade a 2 (north a))).prod (backBase a s)
      (backCost a s+shadeDelta a s) := by
  have g := scored_prod (zeroRows s) (shade a 2 (north a)) (fun _ => shadeBase a)
    (fun c => shadeLow a c + shadeDiff a c) (by
      intro c hc
      rw [shadeDiff,add_sub_cancel]
      exact shade_scored ha 2 (north a) (zero_size hc))
  rw [Multiset.sum_map_add] at g
  exact g

def belowBase (a : ℚ) (s : Side) := childBase a s*backBase a s
def belowCost (a : ℚ) (s : Side) := childCost a s+backCost a s
def belowExtra (a : ℚ) (s : Side) := (south a-north a)*childShare a s+shadeDelta a s

lemma trace_low (ha : a < 0) (s : Side) :
    Scored (testLow (south a) (north a) s) (Frow a (direct s)*belowBase a s)
      (score (needleRow (south a) (direct s))+belowCost a s) := by
  have e := ((south_scored ha (direct s)).mul (child_trace ha (south a) s)).mul (dark_low ha s)
  rw [sub_self,zero_mul,add_zero,mul_assoc (Frow _ _),add_assoc] at e
  exact e

lemma trace_high (ha : a < 0) (s : Side) (w : Jet) :
    Scored (needle w * testHigh (south a) (north a) s)
      ((-1)*2^effective s*Grow a (direct s)*belowBase a s)
      (score (needleRow (north a) (direct s)) - w + Trunk.leaves s +
        belowCost a s + belowExtra a s) := by
  have e := (scored_needle w).mul (((scored_two (effective s)).mul
    (scored_pow (Trunk.leaves s))).mul (((north_scored ha (direct s)).mul
      (child_trace ha (north a) s)).mul (dark_high ha s)))
  unfold belowBase belowCost belowExtra
  unfold testHigh testOrdinary
  unfold shade at e
  convert e using 1 <;> ring

end D7.State
