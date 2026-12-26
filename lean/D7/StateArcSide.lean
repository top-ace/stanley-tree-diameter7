import D7.StateArcChild

/-!
# The two initial coefficients of one side

Absorb one power of Y into each positive child of the selected
centre. This puts the two side contributions at the same order,
with a zero coefficient for a partially filled selected side.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K)

def Arc.level (c : Row) := 3*c.card + r.depth c
def Arc.height (s : Side) := 3*(direct s).card + ((unpadded s).map r.level).sum
def Arc.shadow (c : Row) := (r.b-r.a)*(-1)^c.card
def Arc.scale (s : Side) :=
  ((unpadded s).map r.weight).prod * ((zeroRows s).map r.shadow).prod
def Arc.lines (z : K) (s : Side) := ((positive s).map (r.lin z)).prod
def Arc.flags (s : Side) := ((positive s).map r.flag).prod
def Arc.front (z : K) (s : Side) := r.A (direct s) * r.lines z s
def Arc.back (s : Side) := r.b^(direct s).card * r.flags s

lemma Arc.dark_at (k w : K[X]) {c : Row} (hc : 0 < c.card) :
    eval 0 (darkTerm r.x arcV r.y arcZ r.g k w c) = r.shadow c := by
  have hx := r.x_slot.eval
  have hy : eval 0 r.y = 0 := by simp [Arc.y]
  have hz : eval 0 (arcZ : K[X]) = 1 := by simp [arcZ]
  have hs : eval 0 (starProd r.x r.y arcZ c) = (-1)^c.card := by
    simp [starProd,eval_multiset_prod,Multiset.map_map,hx,hy,hz,Multiset.map_const']
  have hn : 3*c.card ≠ 0 := by omega
  rw [darkTerm,r.Urow_rule]
  simp [Arc.shadow,hs,hy,hc.ne',hn,Arc.g,r.base_slot.eval,hz]

lemma Arc.dark_prod (k w : K[X]) (s : Side) :
    eval 0 ((zeroRows s).map (darkTerm r.x arcV r.y arcZ r.g k w)).prod =
      ((zeroRows s).map r.shadow).prod := by
  rw [eval_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ hc =>
    r.dark_at k w (zero_size hc))

lemma Arc.child_front (z : K) (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) (k : r.Tuned z p.2) :
    Starts (r.level p.2) (r.weight p.2 * r.lin z p) (litTerm r.x arcV r.y arcZ r.x p) := by
  rw [r.lit_rule]
  have f : Starts (3*p.2.card) (1:K) (X^(3*p.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul (r.left_start p h k)

lemma Arc.child_back (p : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.level p.2) (r.weight p.2 * r.flag p) (r.y*litTerm r.x arcV r.y arcZ arcV p) := by
  rw [r.lit_rule,mul_left_comm]
  have f : Starts (3*p.2.card) (1:K) (X^(3*p.2.card)) := ⟨1,by simp,eval_one⟩
  simpa only [one_mul,Arc.level] using f.mul (r.right_start p h)

lemma Arc.front_start (z : K) (s : Side) (h : ∀ i : ℕ, r.a ≠ i)
    (k : ∀ p ∈ positive s, r.Tuned z p.2) :
    Starts (r.height s) (r.scale s*r.front z s) (leftState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.A (direct s)) (terminalProd r.x arcZ (direct s)) :=
    ⟨_,r.Urow_rule _,(r.Urow_slot h _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2)
    (fun p => r.weight p.2 * r.lin z p) (litTerm r.x arcV r.y arcZ r.x)
    (fun p hp => r.child_front z p h (k p hp))
  rw [Multiset.prod_map_mul] at a
  have e := (d.mul a).mul (starts_zero (r.dark_prod 1 r.x s))
  rw [add_zero] at e
  simp only [Arc.height,Arc.scale,Arc.front,Arc.lines,unpadded,Multiset.map_map,
    Function.comp_def,leftState,ordinaryTerm]
  convert e using 1
  ring

lemma Arc.back_start (s : Side) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.height s) (r.scale s*r.back s) (rightState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.b^(direct s).card)
      (r.y^(direct s).card*terminalProd arcV arcZ (direct s)) :=
    ⟨_,r.Wrow_rule _,(r.Wrow_slot _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2)
    (fun p => r.weight p.2 * r.flag p) (fun p => r.y*litTerm r.x arcV r.y arcZ arcV p)
    (fun p _ => r.child_back p h)
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate] at a
  have e := ((d.mul a).mul (starts_zero (r.dark_prod r.y arcV s))).scale
    (show eval 0 (arcZ^Trunk.leaves s : K[X]) = 1 by simp [arcZ])
  rw [add_zero,one_mul] at e
  simp only [Arc.height,Arc.scale,Arc.back,Arc.flags,unpadded,Multiset.map_map,
    Function.comp_def,rightState,ordinaryTerm,effective,pow_add]
  convert e using 1 <;> ring

end D7.State
