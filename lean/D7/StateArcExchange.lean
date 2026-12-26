import D7.StateArcSides

/-!
# The forced exchange

On the affected ratio the two products of affine factors differ by
a nonzero constant in z. This forces an exchange of the short packets,
so both positive sides have the same number of children.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {s t u w : Side} {r : Arc K} {p : Tag}

def Arc.cost (r : Arc K) (s : Side) := r.b^effective s / r.A (direct s)
def Arc.push (r : Arc K) (z : K) (s : Side) :=
  ((positive s).map fun j => r.a-j.2.card*z-j.1).prod

lemma Arc.whole_eq (e : r.whole s) (z : K) :
    r.test z s = r.push z s - r.cost s := by
  have k : r.lines z s = r.push z s :=
    congrArg Multiset.prod (Multiset.map_congr rfl fun p hp =>
      show r.lin z p = _ from ite_eq_left (e p hp))
  rw [Arc.test,k,r.back_eq,ite_eq_left e,Arc.cost]

lemma Avoids.test_eq {c : Row} (k : Avoids c s) (hs : positive s ≠ 0)
    (h : r.Generic) (e : r.hit c) (z : K) : r.test z s = 1 := by
  have a : r.lines z s = 1 := by
    apply Multiset.prod_eq_one
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hi
    exact ite_eq_right (k.no_hit h e hj)
  rw [Arc.test,a,r.back_eq,ite_eq_right (k.not_whole h e hs),zero_div,sub_zero]

lemma Arc.push_eval (r : Arc K) (z : K) (s : Side) :
    eval z (r.rays (positive s)) = r.push z s := by
  simp [Arc.rays,Arc.push,eval_multiset_prod,Multiset.map_map,Arc.ray_eval]

variable [CharZero K]

lemma Split.raw (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) (z : K) :
    r.push z s-r.cost s = r.push z u-r.cost u := by
  have f : r.Focus := ⟨h,_,m.change.valid,e⟩
  have g := f.read m.win z
  rw [Arc.whole_eq (m.whole h e),Arc.whole_eq (m.inverse.whole h e),
    m.away.test_eq m.ht h e,m.away'.test_eq m.inverse.ht h e,mul_one,mul_one] at g
  exact g

lemma Split.cost_ne (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) :
    r.cost s ≠ r.cost u := by
  intro eq
  have hr : r.rays (positive s) = r.rays (positive u) := by
    apply Polynomial.funext
    intro z
    rw [r.push_eval,r.push_eval]
    have f := m.raw h e z
    rw [eq] at f
    exact sub_left_injective f
  apply m.ne
  apply Multiset.eq_of_le_of_card_le _ m.card.1.ge
  exact h.rays_le (fun j hj => ⟨positive_size hj,m.whole h e j hj⟩)
    (m.inverse.whole h e) hr

lemma Split.diff (m : Split p s t u w) (h : r.Generic) (e : r.hit p.2) (z : K) :
    r.push z s-r.push z u = r.cost s-r.cost u := by
  linear_combination m.raw h e z

omit [CharZero K] in
lemma SameHead.cost (k : SameHead s t) (r : Arc K) : r.cost s = r.cost t := by
  rw [Arc.cost,Arc.cost,k.1,k.2]

lemma Split.exchange (m : Split p s t u w) : SameHead s w ∧ SameHead t u := by
  obtain ⟨r,h,e⟩ := moving_root m.change.valid
  exact (m.win.heads m.hs m.ht).resolve_left (fun a => m.cost_ne h e (a.1.cost r))

lemma Split.equal_size (m : Split p s t u w) : (positive s).card = (positive t).card := by
  have g := m.exchange.1.1
  rw [effective,effective,m.exchange.1.2] at g
  exact (Nat.add_left_cancel g).trans m.card.2.symm

end D7.State
