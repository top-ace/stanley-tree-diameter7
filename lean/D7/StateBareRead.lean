import D7.StateBareDelay

/-!
# Assigning the original a priori labels on the active side

After cancellation the delayed term is identical for the two trees.
Each proper group therefore gives its complete linear factor list.
If all positive rows lie in a group, the already known type table
suffices. This includes every singular case with at least two positive
children, independently of the zero-child allocation.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] (r : Arc K) {s t u w : Side} {z : K}

lemma Arc.total_response (h : bothLit s t) : r.total s t = r.y*r.response s t := by
  rw [Arc.total,positive_centres _ _ _ _ _ h.1 h.2,twoJoin,Arc.response]
  ring

lemma Arc.response_eq (h : r.Ready z) (m : Singular s t u w) :
    r.response s t=r.response u w := by
  have hn : r.y ≠ 0 := mul_ne_zero (pow_ne_zero 2 X_ne_zero)
    (fun e => h.root (r.base_slot.eval.symm.trans (by rw [e,eval_zero])))
  have e : r.total s t=r.total u w := m.compare.core _ _ _ _ _ r.rule
  rw [r.total_response m.lit,r.total_response m.right_lit] at e
  exact mul_left_cancel₀ hn e

lemma Arc.shadow_pair (m : Singular s t u w) :
    r.zeroCost s*r.zeroCost t=r.zeroCost u*r.zeroCost w := by
  have k := packet_weights m.compare m.lit
  have a := congrArg (fun l => (l.map fun n : ℕ => (r.b-r.a)*(-1)^n).prod) k
  simp only [widths,Multiset.map_add,Multiset.prod_add,Multiset.map_map] at a
  exact a

lemma Arc.bareScale_eq (m : Singular s t u w) (p : unpadded t=unpadded w) :
    r.bareScale s t = r.bareScale u w := by
  rw [Arc.bareScale,Arc.bareScale,Arc.scale,Arc.scale,p]
  change r.zeroCost s*(_*r.zeroCost t) = r.zeroCost u*(_*r.zeroCost w)
  rw [mul_left_comm,mul_left_comm (r.zeroCost u),r.shadow_pair m]

lemma Arc.bareScale_ne (h : r.Ready z) : r.bareScale s t ≠ 0 := by
  have g := (mul_ne_zero_iff.mp (r.common_nonzero h s)).1
  exact mul_ne_zero (mul_ne_zero_iff.mp g).2 (mul_ne_zero_iff.mp (r.common_nonzero h t)).1

variable {r} [CharZero K]

lemma Arc.Focus.bare_equation (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) (z : K) : r.bareFactor z s t = r.bareFactor z u w := by
  obtain ⟨c,hc,e⟩ := h.target
  have ready := h.gen.ready hc e z
  let a := r.cal c z
  have v : ¬a.whole w := by
    rw [a.whole_rows,←(m.many n).1,←a.whole_rows]
    exact i
  have k : a.height t = a.height w := by
    rw [Arc.height,Arc.height,(m.many n).1,m.direct_size]
  have g := a.bare_start ready m.es i
  rw [k,a.bareScale_eq m (m.many n).1] at g
  exact mul_left_cancel₀ (a.bareScale_ne ready)
    (g.of_eq (a.bare_start ready m.eu v) (a.response_eq ready m))

lemma Arc.Focus.bare_lines (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) (z : K) : r.lines z t=r.lines z w := by
  have g := h.bare_equation m n i z
  obtain ⟨e,f⟩ := m.many n
  have d : r.delay t=r.delay w := by rw [Arc.delay,Arc.delay,e]
  rw [Arc.bareFactor,Arc.bareFactor,Arc.front,Arc.front,d,m.rate,
    m.active_direct (Multiset.card_pos.mp (by omega)),h.gen.offset_eq f] at g
  exact mul_left_cancel₀ (r.A_nonzero h.gen.away _) (mul_left_cancel₀
    (h.offset u) (sub_left_injective g))

lemma Arc.Focus.bare_group (h : r.Focus) (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    (i : ¬ r.whole t) : r.group t = r.group w := by
  have e : r.rays (r.group t) = r.rays (r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.one_ray,r.one_ray]
    exact h.bare_lines m n i z
  have g (v : Side) : ∀ j ∈ r.group v, 0 < j.2.card ∧ r.hit j.2 :=
    fun _ hj => ⟨positive_size (Multiset.mem_filter.mp hj).1,(Multiset.mem_filter.mp hj).2⟩
  exact le_antisymm (h.gen.rays_le (g t) (fun j hj => (g w j hj).2) e)
    (h.gen.rays_le (g w) (fun j hj => (g t j hj).2) e.symm)

lemma Singular.must_cover (m : Singular s t u w) (n : 2 ≤ (positive t).card)
    {p : Tag} (e : Changes s t u w p) : Covers p.2 t := by
  obtain ⟨r,h,a⟩ := moving_root e.valid
  have k : r.Focus := ⟨h,_,e.valid,a⟩
  have i : r.whole t := by
    by_contra g
    apply e
    simpa only [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add,Arc.group,
      Multiset.count_filter,ite_eq_left a] using congrArg (Multiset.count p) (k.bare_group m n g)
  exact fun j hj => h.ratio a (i _ hj)

theorem Singular.many_tags (m : Singular s t u w) (n : 2 ≤ (positive t).card) :
    positive t=positive w := by
  apply Multiset.ext.mpr
  intro p
  by_contra h
  have e : Changes s t u w p := by
    unfold Changes
    rwa [(bare_parts m.es).2,(bare_parts m.eu).2,zero_add,zero_add]
  obtain ⟨q,g,i,j⟩ := changes_in_fibre e (m.compare.positive_types m.heads)
  exact j ((m.must_cover n e).unique (m.must_cover n g)
    (Multiset.card_pos.mp (by omega)) i)

end D7.State
