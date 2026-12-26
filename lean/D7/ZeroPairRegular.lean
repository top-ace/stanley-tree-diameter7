import D7.ZeroPairGap

/-!
# Cancelling the unequal coefficient at all positive x

A weighted polynomial identity on the positive rational axis can be
divided by any weight with nonzero constant after clearing denominators.
The conclusion includes isolated positive zeros of that weight.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def OnRay (f : ℚ → ℚ) : Prop :=
  ∃ p q : R, ∀ x : ℚ, 0 ≤ x → eval x q ≠ 0 ∧ eval x p = f x * eval x q

lemma const_ray (c : ℚ) : OnRay (fun _ => c) := ⟨C c,1,fun x _ => by simp⟩

lemma variable_ray : OnRay (fun x => x) := ⟨X,1,fun x _ => by simp⟩

variable {f g : ℚ → ℚ}

lemma OnRay.add (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x+g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*s+r*q,q*s,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [eval_mul,eval_add,eval_mul,eval_mul,u,v]
  exact ⟨mul_ne_zero l m,by ring⟩

lemma OnRay.mul (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x*g x) := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  refine ⟨p*r,q*s,fun x hx => ?_⟩
  obtain ⟨l,u⟩ := h x hx
  obtain ⟨m,v⟩ := k x hx
  rw [eval_mul,eval_mul,u,v]
  exact ⟨mul_ne_zero l m,by ring⟩

lemma OnRay.sub (a : OnRay f) (b : OnRay g) : OnRay (fun x => f x-g x) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using a.add ((const_ray (-1)).mul b)

lemma OnRay.sum {α : Type} (l : Multiset α) {F : ℚ → α → ℚ}
    (h : ∀ i, OnRay (fun x => F x i)) : OnRay (fun x => (l.map (F x)).sum) := by
  induction l using Multiset.induction_on with
  | empty => simpa using const_ray 0
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i).add ih

lemma OnRay.prod {α : Type} (l : Multiset α) {F : ℚ → α → ℚ}
    (h : ∀ i, OnRay (fun x => F x i)) : OnRay (fun x => (l.map (F x)).prod) := by
  induction l using Multiset.induction_on with
  | empty => simpa using const_ray 1
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (h i).mul ih

theorem cancel_on_ray (a : OnRay f) (b : OnRay g) (h0 : f 0 ≠ 0)
    (e : ∀ x : ℚ, 0<x → f x * g x=0) : ∀ x : ℚ, 0<x → g x=0 := by
  obtain ⟨p,q,h⟩ := a
  obtain ⟨r,s,k⟩ := b
  have hp : p ≠ 0 := by
    intro he
    obtain ⟨l,u⟩ := h 0 le_rfl
    rw [he,eval_zero] at u
    exact (mul_ne_zero h0 l) u.symm
  have he : p*r=0 := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0<x at hx
    change eval x _=eval x _
    rw [eval_mul,(h x hx.le).2,(k x hx.le).2,mul_mul_mul_comm,e x hx,zero_mul,eval_zero]
  have hr := (mul_eq_zero.mp he).resolve_left hp
  intro x hx
  obtain ⟨l,u⟩ := k x hx.le
  rw [hr,eval_zero] at u
  exact (mul_eq_zero.mp u.symm).resolve_right l

lemma simple_rate_ray {w z : ℚ} (hw : 0<w) (hz : 0<z) (i : ℕ) :
    OnRay (fun x => x*z^i/(w+x*z^i)) := by
  refine ⟨X*C (z^i),C w+X*C (z^i),fun x hx => ?_⟩
  rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  have hn : w+x*z^i ≠ 0 := by positivity
  exact ⟨hn,(div_mul_cancel₀ _ hn).symm⟩

lemma scores_ray {w z : ℚ} (hw : 0<w) (hz : 0<z) (m : ℕ) (l : TypedTable) :
    OnRay (fun x => responseSum x z m w l) := by
  apply OnRay.sum
  intro i
  exact (simple_rate_ray hw hz (encodeType m i.1)).mul (simple_rate_ray one_pos hz i.2)

lemma gap_ray {z : ℚ} (hz : 0<z) (m : ℕ) (s : Trunk.Side) :
    OnRay (fun x => scoreGap x z m s) :=
  (scores_ray (pow_pos hz _) hz m _).sub (scores_ray one_pos hz m _)

lemma masses_ray (z w : ℚ) (m : ℕ) (s : Trunk.Side) :
    OnRay (fun x => massOfTypes x z m w s) := by
  apply OnRay.prod
  intro k
  exact (const_ray _).add (variable_ray.mul (const_ray _))

lemma weight_ray (z : ℚ) (m : ℕ) (s t : Trunk.Side) :
    OnRay (fun x => weightGap x z m s t) := by
  have e (s t : Trunk.Side) :=
    ((masses_ray z (z^m) m s).mul
      ((const_ray (z^m)).add (variable_ray.mul (const_ray ((z^m)^degree t))))).mul
        (masses_ray z 1 m t)
  exact (e s t).sub (e t s)

end D7.Zero
