import D7.StateArcOpen

/-!
# Decoding the linear factors

Since a is transcendental, equality of (a−h)/p forces equality of
both integers p and h. On one moving root a common p then forces
the same terminal row.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {p q : Tag} {s t u w : Side}

def Arc.ray (r : Arc K) (p : Tag) : K[X] := C (r.a-p.1)-C (p.2.card:K)*X
def Arc.rays (r : Arc K) (l : Multiset Tag) : K[X] := (l.map r.ray).prod

lemma Arc.ray_eval (r : Arc K) (z : K) (p : Tag) :
    eval z (r.ray p) = r.a - p.2.card*z - p.1 := by
  simp only [Arc.ray,eval_sub,eval_C,eval_mul,eval_X]
  ring

lemma Arc.rays_eval (r : Arc K) (z : K) (l : Multiset Tag) :
    eval z (r.rays (l.filter fun p => r.hit p.2)) = (l.map (r.lin z)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp [Arc.rays]
  | cons p l ih =>
    rw [Multiset.filter_cons,Multiset.map_cons,Multiset.prod_cons,←ih]
    by_cases h : r.hit p.2
    · rw [ite_eq_left h,Multiset.singleton_add,Arc.rays,Multiset.map_cons,Multiset.prod_cons,←Arc.rays,
        eval_mul,r.ray_eval,Arc.lin,ite_eq_left h]
    rw [ite_eq_right h,zero_add,Arc.lin,ite_eq_right h,one_mul]

lemma Arc.one_ray (r : Arc K) (s : Side) (z : K) :
    eval z (r.rays (r.group s)) = r.lines z s := r.rays_eval _ _

lemma Arc.rays_add (r : Arc K) (l k : Multiset Tag) : r.rays (l+k) = r.rays l*r.rays k := by
  simp [Arc.rays]

lemma Arc.Generic.ray_ne (h : r.Generic) (p : Tag) : r.ray p ≠ 0 := by
  intro e
  apply sub_ne_zero.mpr (h.away p.1)
  simpa [Arc.ray] using congrArg (eval 0) e

lemma Arc.Generic.distinguish (h : r.Generic) (hp : 0 < p.2.card)
    (a : r.hit p.2) (b : r.hit q.2)
    (e : (r.a-p.1)*q.2.card = (r.a-q.1)*p.2.card) : p=q := by
  have eq : (X-(p.1:Uni))*(q.2.card:Uni) = (X-(q.1:Uni))*(p.2.card:Uni) := by
    obtain ⟨f,hf,he⟩ := h
    apply hf
    simp only [_root_.map_mul,_root_.map_sub,map_natCast,he]
    exact e
  have e₀ := congrArg (eval 0) eq
  have e₁ := congrArg (eval 1) eq
  simp only [eval_mul,eval_sub,eval_X,eval_natCast] at e₀ e₁
  have n : (p.2.card:ℚ) = q.2.card := by linear_combination e₀-e₁
  have m : p.2.card = q.2.card := by exact_mod_cast n
  have k : (p.1:ℚ) = q.1 := by
    rw [←n] at e₀
    have g := mul_right_cancel₀ (Nat.cast_ne_zero (R:=ℚ) |>.mpr hp.ne') e₀
    exact sub_right_injective g
  unfold Arc.hit at a b
  rw [m] at a
  exact Prod.ext (by exact_mod_cast k) (h.inj (a.trans b.symm))

variable [CharZero K]

lemma Arc.Generic.ray_mem (h : r.Generic) (hp : 0 < p.2.card) (a : r.hit p.2)
    {l : Multiset Tag} (hl : ∀ q ∈ l, r.hit q.2) (hd : r.ray p ∣ r.rays l) : p ∈ l := by
  let z := (r.a-p.1)/(p.2.card:K)
  have ne : (p.2.card:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : eval z (r.ray p) = 0 := by
    rw [Arc.ray_eval]
    unfold z
    field_simp
    ring
  obtain ⟨f,ef⟩ := hd
  have ex : eval z (r.rays l) = 0 := by rw [ef,eval_mul,he,zero_mul]
  rw [Arc.rays,eval_multiset_prod,Multiset.prod_eq_zero_iff] at ex
  obtain ⟨u,hu,eu⟩ := Multiset.mem_map.mp ex
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hu
  rw [h.distinguish hp a (hl q hq) ?_]
  · exact hq
  rw [r.ray_eval] at eu
  unfold z at eu
  field_simp at eu
  linear_combination -eu

lemma Arc.Generic.rays_le (h : r.Generic) {l k : Multiset Tag}
    (hl : ∀ p ∈ l, 0 < p.2.card ∧ r.hit p.2) (hk : ∀ q ∈ k, r.hit q.2)
    (e : r.rays l = r.rays k) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons p l ih =>
    have a := hl p (Multiset.mem_cons_self _ _)
    have hd : r.ray p ∣ r.rays k := by
      rw [←e,Arc.rays,Multiset.map_cons,Multiset.prod_cons]
      exact dvd_mul_right _ _
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem (h.ray_mem a.1 a.2 hk hd)
    simp only [Arc.rays,Multiset.map_cons,Multiset.prod_cons] at e
    exact Multiset.cons_le_cons _ (ih (fun p hp => hl p (Multiset.mem_cons_of_mem hp))
      (fun q hq => hk q (Multiset.mem_cons_of_mem hq)) (mul_left_cancel₀ (h.ray_ne _) e))

omit [CharZero K] in
lemma Arc.valid_group (r : Arc K) (s t : Side) :
    ∀ p ∈ r.group s+r.group t, 0 < p.2.card ∧ r.hit p.2 := by
  have f {v : Side} {p : Tag} (h : p ∈ r.group v) : 0 < p.2.card ∧ r.hit p.2 :=
    ⟨positive_size (Multiset.mem_filter.mp h).1,(Multiset.mem_filter.mp h).2⟩
  intro p hp
  exact (Multiset.mem_add.mp hp).elim f f

theorem Arc.Focus.group_pair (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) :
    r.group s+r.group t = r.group u+r.group w := by
  have e : r.rays (r.group s+r.group t) = r.rays (r.group u+r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.rays_add,r.rays_add,eval_mul,eval_mul,r.one_ray,r.one_ray,r.one_ray,r.one_ray]
    exact h.line_pair m a b z
  exact le_antisymm (h.gen.rays_le (r.valid_group s t)
    (fun p hp => (r.valid_group u w p hp).2) e) (h.gen.rays_le (r.valid_group u w)
      (fun p hp => (r.valid_group s t p hp).2) e.symm)

end D7.State
