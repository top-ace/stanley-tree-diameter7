import D7.StateArcShift

/-!
# Simultaneous initial terms at two parameters

The order is exactly the earlier height. The transfer of a child
outside the ratio contributes the same factor in both centre states.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (x y : Arc K) (z : K)

def crossShadow (d : Row) := (bridge x y*y.a-x.a)*(bridge x y-1)^d.card
def crossWeight (d : Row) := if x.hit d then x.A d else shiftTerm x y d
def crossLine (w : Arc K) (j : Tag) :=
  if x.hit j.2 then w.a - j.2.card*z - j.1 else 1
def crossLines (w : Arc K) (s : Side) := ((positive s).map (crossLine x z w)).prod
def crossScale (s : Side) := ((unpadded s).map (crossWeight x y)).prod *
  ((zeroRows s).map (crossShadow x y)).prod
def crossCommon (s : Side) := crossScale x y s*x.A (direct s)
def crossTest (s : Side) := crossLines x z x s-transferCost x y s*crossLines x z y s
def Follows (s : Side) := ∀ j ∈ positive s, x.hit j.2 → y.hit j.2

variable {x y} {c d : Row} {s t u w : Side}

lemma cross_dark (x y : Arc K) (c : Row) (k w : K[X]) (hd : 0 < d.card) :
    eval 0 (darkTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) k w d) =
      crossShadow x y d := by
  have hx := x.x_slot.eval
  have hy := (cross_y_slot x y c z).eval
  have hz : eval 0 (arcZ : K[X]) = 1 := by simp [arcZ]
  have hs : eval 0 (starProd x.x (crossY x y c z) arcZ d) = (bridge x y-1)^d.card := by
    simp [starProd,eval_multiset_prod,Multiset.map_map,hx,hy,hz,Multiset.map_const',
      sub_eq_add_neg]
  have hn : 3*d.card ≠ 0 := by omega
  rw [darkTerm,x.Urow_rule,y.Urow_rule]
  simp [crossShadow,hs,hy,hn,crossG,hz]

lemma cross_dark_prod (x y : Arc K) (c : Row) (k w : K[X]) (s : Side) :
    eval 0 ((zeroRows s).map
      (darkTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) k w)).prod =
        ((zeroRows s).map (crossShadow x y)).prod := by
  rw [eval_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ hd =>
    cross_dark z x y c k w (zero_size hd))

variable [CharZero K]

lemma Cross.branch (k : Cross x y c) (w : Arc K) (j : Tag) (a : x.hit j.2 → y.hit j.2) :
    Starts (x.level j.2) (crossWeight x y j.2*crossLine x z w j)
      (litTerm x.x y.x (crossY x y c z) arcZ w.x j) := by
  rw [cross_lit_rule]
  have h : Starts (x.depth j.2) (crossWeight x y j.2*crossLine x z w j)
      (crossFactor x y c z w j) := by
    by_cases e : x.hit j.2
    · simp only [Arc.depth,crossWeight,crossLine,ite_eq_left e]
      exact k.factor_start z w j e (a e)
    simp only [Arc.depth,crossWeight,crossLine,ite_eq_right e,mul_one]
    exact starts_zero (k.factor_zero z w j)
  have f : Starts (3*j.2.card) (1:K) (X^(3*j.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul h

lemma Cross.side (k : Cross x y c) (w : Arc K) (hw : w.Generic)
    (v : K[X]) (a : Follows x y s) :
    Starts (x.height s) (crossScale x y s*w.A (direct s)*crossLines x z w s)
      (ordinaryTerm x.x y.x (crossY x y c z) arcZ (crossG x y c z) v w.x s) := by
  have d : Starts (3*(direct s).card) (w.A (direct s)) (terminalProd w.x arcZ (direct s)) :=
    ⟨_,w.Urow_rule _,(w.Urow_slot hw.away _).eval⟩
  have f := starts_prod (positive s) (fun p => x.level p.2)
    (fun p => crossWeight x y p.2 * crossLine x z w p)
    (litTerm x.x y.x (crossY x y c z) arcZ w.x)
    (fun p hp => k.branch z w p (a p hp))
  rw [Multiset.prod_map_mul] at f
  have g := (d.mul f).mul (starts_zero (cross_dark_prod z x y c v w.x s))
  rw [add_zero] at g
  simp only [Arc.height,crossScale,crossLines,unpadded,Multiset.map_map,
    Function.comp_def,ordinaryTerm]
  convert g using 1
  ring

lemma Cross.lead (k : Cross x y c) (a : Follows x y s) (v : K[X]) (hv : eval 0 v = -1) :
    Starts (x.height s) (crossCommon x y s * crossTest x y z s)
      (leftState x.x y.x (crossY x y c z) arcZ (crossG x y c z) s +
        v*rightState x.x y.x (crossY x y c z) arcZ (crossG x y c z) s) := by
  have he : eval 0 (crossY x y c z ^ effective s * arcZ^Trunk.leaves s) =
      bridge x y ^ effective s := by simp [arcZ,(cross_y_slot x y c z).eval]
  have g := (k.side z x k.first 1 a).add
    (((k.side z y k.other (crossY x y c z) a).scale he).scale hv)
  unfold crossCommon crossTest leftState rightState
  convert g using 1
  linear_combination -(crossScale x y s * crossLines x z y s) * k.normal s

end D7.State
