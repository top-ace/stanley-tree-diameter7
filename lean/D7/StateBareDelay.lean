import D7.StateBareOffset

/-!
# A two-order delay for each unhit positive row

When a group does not fill the active side, its selected state is at
least two orders later than the unselected one. The coefficient at
that delayed order depends only on the unlabelled rows.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk
open scoped Classical

variable {K : Type} [Field K] (r : Arc K) {s t u w : Side}

def Arc.extra (c : Row) := if r.hit c then 0 else 2
def Arc.delay (s : Side) := ((unpadded s).map r.extra).sum

lemma Arc.delay_ge (a : ¬r.whole t) : 2 ≤ r.delay t := by
  rw [r.whole_rows] at a
  push Not at a
  obtain ⟨c,hc,he⟩ := a
  apply Multiset.le_sum_of_mem
  exact Multiset.mem_map.mpr ⟨c,hc,ite_eq_right he⟩

lemma Arc.high_child (j : Tag) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.level j.2+r.extra j.2) (r.weight j.2*r.b)
      (r.y*litTerm r.x arcV r.y arcZ arcV j) := by
  by_cases e : r.hit j.2
  · have k := r.child_back j h
    simpa only [Arc.flag,Arc.extra,ite_eq_left e,add_zero] using k
  rw [r.lit_rule,mul_left_comm]
  have f : Starts (3*j.2.card) (1:K) (X^(3*j.2.card)) := ⟨1,by simp,eval_one⟩
  have k : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
  have i := starts_zero (r.factor_zero arcV (by simp [arcV]) j h)
  rw [Arc.level,Arc.weight,Arc.depth,Arc.extra,ite_eq_right e,ite_eq_right e,
    ite_eq_right e,add_zero,mul_comm _ r.b]
  simpa only [one_mul,add_zero] using f.mul (k.mul i)

lemma Arc.high_side (s : Side) (h : ∀ i : ℕ, r.a ≠ i) :
    Starts (r.height s+r.delay s) (r.scale s*r.b^effective s)
      (rightState r.x arcV r.y arcZ r.g s) := by
  have d : Starts (3*(direct s).card) (r.b^(direct s).card)
      (r.y^(direct s).card*terminalProd arcV arcZ (direct s)) :=
    ⟨_,r.Wrow_rule _,(r.Wrow_slot _).eval⟩
  have a := starts_prod (positive s) (fun p => r.level p.2+r.extra p.2)
    (fun p => r.weight p.2 * r.b) (fun p => r.y*litTerm r.x arcV r.y arcZ arcV p)
    (fun p _ => r.high_child p h)
  rw [Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    Multiset.map_const',Multiset.prod_replicate,Multiset.sum_map_add] at a
  have e := ((d.mul a).mul (starts_zero (r.dark_prod r.y arcV s))).scale
    (show eval 0 (arcZ^Trunk.leaves s : K[X]) = 1 by simp [arcZ])
  rw [add_zero,one_mul,←add_assoc] at e
  simp only [Arc.height,Arc.scale,Arc.delay,unpadded,Multiset.map_map,
    Function.comp_def,rightState,ordinaryTerm,effective,pow_add]
  convert e using 1 <;> ring

def Arc.bareScale (s t : Side) := r.zeroCost s * r.scale t
def Arc.bareFactor (z : K) (s t : Side) :=
  r.offset s * r.front z t - (if r.delay t=2 then r.b^effective t else 0)
def Arc.response (s t : Side) :=
    (leftState r.x arcV r.y arcZ r.g s + r.x * rightState r.x arcV r.y arcZ r.g s) *
      leftState r.x arcV r.y arcZ r.g t +
    r.x * (leftState r.x arcV r.y arcZ r.g s + arcV * rightState r.x arcV r.y arcZ r.g s) *
      rightState r.x arcV r.y arcZ r.g t

lemma Arc.bare_start {z : K} (h : r.Ready z) (b : effective s=0) (i : ¬ r.whole t) :
    Starts (3+r.height t) (r.bareScale s t*r.bareFactor z s t) (r.response s t) := by
  have e := (Arc.low_switch h b).mul
    (r.front_start z t h.away (fun p _ => h.tune p.2))
  have f := ((Arc.high_switch h b).scale r.x_slot.eval).mul (r.high_side t h.away)
  have q : Starts (3+r.height t)
      (-(r.zeroCost s*r.scale t) * (if r.delay t=2 then r.b^effective t else 0))
      (r.x * (leftState r.x arcV r.y arcZ r.g s + arcV * rightState r.x arcV r.y arcZ r.g s) *
        rightState r.x arcV r.y arcZ r.g t) := by
    have g := r.delay_ge i
    by_cases v : r.delay t=2
    · rw [ite_eq_left v]
      rw [show 1+(r.height t + r.delay t)=3+r.height t by omega] at f
      convert f using 1;ring
    rw [ite_eq_right v,mul_zero]
    exact f.lower (by omega)
  unfold Arc.bareScale Arc.bareFactor Arc.response
  convert e.add q using 1;ring

end D7.State
