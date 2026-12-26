import D7.StateArcFilled

/-!
# Comparison of unfilled groups

The moving-root identity holds for every slope z. A root hitting
neither entire side on the first tree also hits neither entire side
on the second. Thus all the corresponding linear factors are known.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open scoped Classical

structure Window (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  es : 0 < effective s
  et : 0 < effective t

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side}

lemma Window.lists (m : Window s t u w) :
    directPair s t = directPair u w ∧ unpadded s + unpadded t = unpadded u + unpadded w :=
  regular_lists m.compare m.lit m.es m.et

lemma Window.swap (m : Window s t u w) : Window s t w u :=
  ⟨Zero.exchange_right m.compare,m.lit,m.es,m.et⟩

lemma Window.inverse (m : Window s t u w) : Window u w s t := by
  obtain ⟨a,b⟩ := (effective_iff m.compare m.lit).mp ⟨m.es,m.et⟩
  exact ⟨m.compare.symm,(recognize m.compare).mp m.lit,a,b⟩

structure Arc.Focus (r : Arc K) : Prop where
  gen : r.Generic
  target : ∃ c, validRow c ∧ r.hit c

variable [CharZero K]

lemma Arc.Focus.read (h : r.Focus) (m : Window s t u w) (z : K) :
    r.test z s*r.test z t = r.test z u*r.test z w := by
  obtain ⟨c,hc,e⟩ := h.target
  exact (r.cal c z).compare (h.gen.ready hc e z) m.compare m.lit m.es m.et

lemma Arc.Focus.raw (h : r.Focus) (m : Window s t u w) (z : K) :
    (r.front z s-r.back s)*(r.front z t-r.back t) =
      (r.front z u-r.back u)*(r.front z w-r.back w) := by
  have e (v : Side) : r.front z v-r.back v = r.A (direct v) * r.test z v := by
    unfold Arc.test Arc.front
    have hn := r.A_nonzero h.gen.away (direct v)
    field_simp
  have a := congrArg (fun l => (l.map r.A).prod) m.lists.1
  simp only [directPair,Multiset.map_add,Multiset.map_singleton,
    Multiset.prod_add,Multiset.prod_singleton] at a
  rw [e,e,e,e,mul_mul_mul_comm,mul_mul_mul_comm (r.A (direct u)),a,h.read m]

lemma Arc.Focus.no_single (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) (k : r.whole u) (l : ¬ r.whole w) : False := by
  obtain ⟨c,hc,e⟩ := h.target
  have eq := h.raw m 0
  simp only [Arc.front_zero,Arc.back_eq,ite_eq_right a,ite_eq_right b,
    ite_eq_left k,ite_eq_right l,sub_zero] at eq
  have n := r.profile_pair m.lists.1 m.lists.2
  apply h.gen.loss hc e (d:=r.profile w) (n:=effective u) n.symm
    (by rw [Multiset.card_add,Arc.profile_all k,add_comm])
  rw [r.A_add,r.A_add,eq]
  ring

theorem Arc.Focus.unfilled (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) : ¬ r.whole u ∧ ¬ r.whole w := by
  have k : r.whole u → r.whole w → False := by
    intro p q
    apply a
    rw [r.whole_rows]
    intro c hc
    have b : c ∈ unpadded u + unpadded w := by
      rw [←m.lists.2]
      exact Multiset.mem_add.mpr (.inl hc)
    exact (Multiset.mem_add.mp b).elim ((r.whole_rows u).mp p c) ((r.whole_rows w).mp q c)
  exact ⟨fun i => h.no_single m a b i (k i),
    fun j => h.no_single m.swap a b j (fun i => k i j)⟩

theorem Arc.Focus.line_pair (h : r.Focus) (m : Window s t u w)
    (a : ¬ r.whole s) (b : ¬ r.whole t) (z : K) :
    r.lines z s*r.lines z t = r.lines z u*r.lines z w := by
  obtain ⟨i,j⟩ := h.unfilled m a b
  simpa only [Arc.test,Arc.back_eq,ite_eq_right a,ite_eq_right b,ite_eq_right i,ite_eq_right j,
    zero_div,sub_zero] using h.read m z

end D7.State
