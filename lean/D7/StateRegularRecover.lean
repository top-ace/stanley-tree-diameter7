import D7.StateBothActive

/-!
# The regular case with a quiet centre

Once the direct terminal lists have been recovered, the only moving
roots at which cancellation by the quiet centre can fail are roots
of its own row. All such rows have the same proportions. Equal
child types then rule out a discrepancy there as well.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side} {p : Tag}

lemma Arc.quiet (r : Arc K) (z : K) (e : positive s=0) :
    r.test z s = 1-r.b^(direct s).card/r.A (direct s) := by
  simp [Arc.test,Arc.back,Arc.flags,Arc.lines,e]

lemma Arc.quiet_ne (h : r.Generic) (a : ¬r.hit (direct s)) :
    1-r.b^(direct s).card/r.A (direct s) ≠ 0 := by
  exact sub_ne_zero.mpr fun hq => a ((div_eq_one_iff_eq
    (r.A_nonzero h.away _)).mp hq.symm).symm

lemma Arc.Focus.quiet_lines [CharZero K] (h : r.Focus) (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0)
    (e : ¬r.hit (direct s)) (z : K) : r.lines z t = r.lines z w := by
  obtain ⟨i,j,n⟩ := one_aligned m.compare m.lit m.es m.et a b k
  have eq := h.read m z
  rw [r.quiet z a,r.quiet z k,←i] at eq
  have g := mul_left_cancel₀ (Arc.quiet_ne h.gen e) eq
  have r0 := m.lists.2
  rw [show unpadded s = 0 by simp [unpadded,a],show unpadded u = 0 by simp [unpadded,k],
    zero_add,zero_add] at r0
  have wh : r.whole t ↔ r.whole w := by rw [r.whole_rows,r.whole_rows,r0]
  rw [Arc.test,Arc.test,r.back_eq,r.back_eq,propext wh,n,j] at g
  exact sub_left_injective g

lemma Window.quiet_ratio (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0) (e : Changes s t u w p) :
    (direct s).card • p.2 = p.2.card • direct s := by
  obtain ⟨r,h,i⟩ := moving_root e.valid
  have f : r.Focus := ⟨h,_,e.valid,i⟩
  apply h.ratio i
  by_contra hn
  have hr : r.rays (r.group t) = r.rays (r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.one_ray,r.one_ray]
    exact f.quiet_lines m a b k hn z
  have good (x : Side) : ∀ j ∈ r.group x, 0 < j.2.card ∧ r.hit j.2 :=
    fun _ hj => ⟨positive_size (Multiset.mem_filter.mp hj).1,(Multiset.mem_filter.mp hj).2⟩
  have he := le_antisymm (h.rays_le (good t) (fun j hj => (good w j hj).2) hr)
    (h.rays_le (good w) (fun j hj => (good t j hj).2) hr.symm)
  apply e
  simpa only [a,k,zero_add,Arc.group,Multiset.count_filter,ite_eq_left i] using
    congrArg (Multiset.count p) he

lemma Window.quiet_one (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0)
    (c : centres s t = centres u w) : allChildren s t = allChildren u w := by
  by_contra he
  obtain ⟨p,hp⟩ := m.changed he
  obtain ⟨q,hq,n,e⟩ := changes_in_fibre hp (m.compare.positive_types c)
  have g := m.es
  rw [effective,a,Multiset.card_zero,add_zero] at g
  apply e
  apply row_cancel g
  rw [m.quiet_ratio a b k hp,m.quiet_ratio a b k hq,n]

lemma Window.quiet (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) : allChildren s t = allChildren u w := by
  by_cases d : zeroRows t=0
  · exact opposite_children m.compare m.lit a d
  have i : zeroRows s ≠ 0 := fun e => active_free m.compare.left e a
  have k := affected_centres m.compare m.lit i d
  rcases one_direct_pair m.compare m.lit m.es m.et a b with ⟨hu,_⟩|⟨hw,_⟩
  · exact m.quiet_one a b hu k
  exact (m.swap.quiet_one a b hw (k.trans (add_comm _ _))).trans (add_comm _ _)

theorem Window.recover (m : Window s t u w) : allChildren s t = allChildren u w := by
  by_cases a : positive s = 0 <;> by_cases b : positive t = 0
  · exact regular_no_children m.compare m.lit m.es m.et (by rw [a,b,zero_add])
  · exact m.quiet a b
  · exact (add_comm _ _).trans ((m.turn.quiet b a).trans (add_comm _ _))
  exact both_active m.compare m.lit a b

theorem regular_recover (m : Match s t u w) (h : bothLit s t)
    (a : 0 < effective s) (b : 0 < effective t) : allChildren s t = allChildren u w :=
  Window.recover ⟨m,h,a,b⟩

end D7.State
