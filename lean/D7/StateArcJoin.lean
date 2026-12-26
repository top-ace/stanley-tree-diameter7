import D7.StateArcSide

/-!
# Extracting the moving-root product from the cut table

The zero rows and the positive rows outside the moving root contribute
only common nonzero factors. The ordinary cut table therefore determines
the product of the two normalized linear-factor expressions.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K : Type} [Field K] (r : Arc K)

def Arc.test (z : K) (s : Side) := r.lines z s - r.back s / r.A (direct s)
def Arc.common (s : Side) := r.scale s * r.A (direct s)
def Arc.total (s t : Side) :=
  scaledCore (n:=2) r.x arcV r.y arcZ r.g s t

structure Arc.Ready (z : K) : Prop where
  away : ∀ i : ℕ, r.a ≠ i
  distinct : r.b ≠ r.a
  root : r.b ≠ 0
  tune : ∀ c : Row, r.Tuned z c

variable {s t u w : Side} {z : K}

lemma Arc.A_nonzero (h : ∀ i : ℕ, r.a ≠ i) (c : Row) : r.A c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  exact sub_ne_zero.mpr (h i) hi

lemma Arc.common_nonzero (h : r.Ready z) (s : Side) : r.common s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (r.A_nonzero h.away _)
  · apply Multiset.prod_ne_zero
    intro e
    obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp e
    unfold Arc.weight at hc
    split at hc
    · exact r.A_nonzero h.away c hc
    next he => exact he (sub_eq_zero.mp hc)
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨c,_,hc⟩ := Multiset.mem_map.mp e
  exact mul_ne_zero (sub_ne_zero.mpr h.distinct) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

lemma Arc.side_start (h : r.Ready z) (s : Side) (w : K[X]) (hw : eval 0 w = -1) :
    Starts (r.height s) (r.common s * r.test z s)
      (leftState r.x arcV r.y arcZ r.g s + w*rightState r.x arcV r.y arcZ r.g s) := by
  have f := (r.front_start z s h.away (fun p _ => h.tune p.2)).add
    ((r.back_start s h.away).scale hw)
  unfold Arc.common Arc.test
  unfold Arc.front at f
  have hn := r.A_nonzero h.away (direct s)
  convert f using 1
  field_simp
  ring

lemma Arc.total_start (h : r.Ready z) (e : bothLit s t) :
    Starts (2+(r.height s+r.height t)) (r.b*(r.common s*r.common t)*(r.test z s*r.test z t))
      (r.total s t) := by
  rw [Arc.total,positive_centres _ _ _ _ _ e.1 e.2,twoJoin]
  have l := r.front_start z s h.away (fun p _ => h.tune p.2)
  have k := (r.back_start s h.away).scale r.x_slot.eval
  have m := (l.mul (r.side_start h t r.x r.x_slot.eval)).add
    (k.mul (r.side_start h t arcV (by simp [arcV])))
  have a : Starts 2 r.b r.y := ⟨_,rfl,r.base_slot.eval⟩
  have eq : r.scale s * r.front z s + -1*(r.scale s*r.back s) =
      r.common s * r.test z s :=
    (l.add k).eq (r.side_start h s r.x r.x_slot.eval)
  have g := a.mul m
  rw [←add_mul,eq] at g
  convert g using 1
  ring

lemma Arc.common_pair (d : directPair s t = directPair u w)
    (p : unpadded s + unpadded t = unpadded u + unpadded w)
    (q : zeroRows s + zeroRows t = zeroRows u + zeroRows w) :
    r.height s+r.height t = r.height u+r.height w ∧
      r.common s*r.common t = r.common u*r.common w := by
  have e := congrArg (fun l => (l.map Multiset.card).sum) d
  have f := congrArg (fun l => (l.map r.A).prod) d
  have g := congrArg (fun l => (l.map r.level).sum) p
  have k := congrArg (fun l => (l.map r.weight).prod) p
  have a := congrArg (fun l => (l.map r.shadow).prod) q
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,Multiset.sum_add,
    Multiset.sum_singleton,Multiset.prod_add,Multiset.prod_singleton] at e f g k a
  constructor
  · unfold Arc.height
    omega
  unfold Arc.common
  rw [mul_mul_mul_comm (r.scale s),mul_mul_mul_comm (r.scale u),f]
  unfold Arc.scale
  rw [mul_mul_mul_comm ((unpadded s).map r.weight).prod,
    mul_mul_mul_comm ((unpadded u).map r.weight).prod,k,a]

theorem Arc.compare (h : r.Ready z) (m : Match s t u w) (e : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    r.test z s*r.test z t = r.test z u*r.test z w := by
  obtain ⟨a,b⟩ := regular_lists m e hs ht
  obtain ⟨i,j⟩ := r.common_pair a b (regular_zero_rows m e hs ht)
  have g := r.total_start h e
  rw [i,j] at g
  have k := g.of_eq (r.total_start h ((recognize m).mp e)) (m.core _ _ _ _ _ r.rule)
  exact mul_left_cancel₀ (mul_ne_zero h.root (mul_ne_zero
    (r.common_nonzero h _) (r.common_nonzero h _))) k

end D7.State
