import D7.StateLabels
import D7.StateWeights

/-!
# Three states on the pruned tree

The palette is scaled at every original vertex. For
`y * (1+v) + g = z * (1+x+g)`, a single leaf supplies the common
factor `1+x+g` times the vector `(1,z,0)`. The three entries of
`transfer` are the messages sent to a parent in states 0, 1 and *.
All formulas here are polynomial, including at g = 0.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts

abbrev Vector3 (K : Type) := Fin 3 → K

variable {K : Type} [CommRing K] (x v y z g : K)

def vertex (x y g : K) : Vector3 K := ![y,x,g]
def extra (x v y g : K) : Vector3 K := ![1-y,v*y-x,-(y+x+g)]
def tip (z : K) : Vector3 K := ![1,z,0]

def transfer (x v y g : K) (w : Vector3 K) : Vector3 K :=
  ![w 0 + x * w 1 + g * w 2, y * w 0 + v*y * w 1 + g * w 2,
    y * w 0 + x * w 1 - (y+x) * w 2]

def message : (n : ℕ) → Shape n → Vector3 K
  | 0, _ => tip z
  | n+1, a =>
    let s : Multiset (Shape n) := a
    if s.card = 0 then tip z else
      transfer x v y g (fun i => (s.map fun b => message n b i).prod)

def side {n : ℕ} (s : Multiset (Shape n)) : Vector3 K :=
  fun i => (s.map fun b => message x v y z g n b i).prod

/-- The two halves joined across their central edge. The common
factor y is retained to permit polynomial specialization. -/
def joined (x v y g : K) (a b : Vector3 K) : K :=
  ∑ i, vertex x y g i * (a i * transfer x v y g b i)

def scaledCore {n : ℕ} (s t : Multiset (Shape n)) : K :=
  joined x v y g (side x v y z g s) (side x v y z g t)

lemma states (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

lemma push_eq (w : Vector3 K) :
    push (vertex x y g) (extra x v y g) w = transfer x v y g w := by
  funext i
  rcases states i with rfl|rfl|rfl <;>
    simp [push,Fin.sum_univ_three,vertex,extra,transfer] <;> ring

lemma transfer_scale (a : K) (w : Vector3 K) (i : Fin 3) :
    transfer x v y g (fun j => a * w j) i = a * transfer x v y g w i := by
  rcases states i with rfl|rfl|rfl <;> simp [transfer] <;> ring

lemma transfer_leaf (he : y * (1+v) + g = z * (1+x+g)) (i : Fin 3) :
    transfer x v y g (fun _ => 1) i = (1+x+g) * tip z i := by
  rcases states i with rfl|rfl|rfl
  · simp [transfer,tip]
  · simp [transfer,tip]
    linear_combination he
  · simp [transfer,tip]

lemma product_powers {α : Type} (m : Multiset α) (a : K) (f : α → ℕ) :
    (m.map fun i => a ^ f i).prod = a ^ (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons i s ih => rw [Multiset.map_cons,Multiset.prod_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,pow_add]

def raw (x v y g : K) (s : Table) := entry (vertex x y g) (extra x v y g) s

lemma side_step {n : ℕ}
    (ih : ∀ (b : Shape n) (i : Fin 3), transfer x v y g (raw x v y g (rooted n b)) i =
      (1+x+g) ^ leafCost n b * message x v y z g n b i)
    (s : Multiset (Shape n)) :
    raw x v y g (centre s) = fun i => (1+x+g) ^ leaves s * side x v y z g s i := by
  funext i
  rw [raw,entry_centre]
  unfold raw at ih
  simp only [push_eq,ih,Multiset.prod_map_mul,product_powers,leafCost_sum,side]

lemma raw_leaf : raw x v y g leaf = fun _ => 1 :=
  funext fun i => entry_leaf _ _ i

lemma transmit (he : y * (1+v) + g = z * (1+x+g)) (n : ℕ) (b : Shape n) (i : Fin 3) :
    transfer x v y g (raw x v y g (rooted n b)) i =
      (1+x+g) ^ leafCost n b * message x v y z g n b i := by
  induction n generalizing i with
  | zero =>
    simpa [rooted,raw_leaf,leafCost,below,arity,message] using transfer_leaf x v y z g he i
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases h : b.card = 0
    · have hb := Multiset.card_eq_zero.mp h
      subst b
      simpa [rooted,sprout,raw_leaf,leafCost,below,arity,message] using
        transfer_leaf x v y z g he i
    change transfer x v y g (raw x v y g (centre b)) i = _
    rw [side_step x v y z g ih,transfer_scale,leafCost_succ h]
    simp only [message,h,ite_false]
    rfl

lemma raw_side (he : y * (1+v) + g = z * (1+x+g)) {n : ℕ} (s : Multiset (Shape n)) :
    raw x v y g (centre s) = fun i => (1+x+g) ^ leaves s * side x v y z g s i :=
  side_step x v y z g (transmit x v y z g he n) s

theorem three_states (he : y * (1+v) + g = z * (1+x+g)) {n : ℕ}
    (s t : Multiset (Shape n)) :
    evaluate (vertex x y g) (extra x v y g) (cutTable s t) =
      (1+x+g) ^ (leaves s + leaves t) * scaledCore x v y z g s t := by
  rw [evaluate_cutTable,pow_add,scaledCore,joined,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [push_eq,←raw,←raw,raw_side x v y z g he,raw_side x v y z g he,transfer_scale]
  ring

end D7.State

