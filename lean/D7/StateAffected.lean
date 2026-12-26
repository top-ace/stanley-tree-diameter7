import D7.StateSample

/-!
# Recovering the affected centre types

The leading-zero test detects ordinary positive vertices, with their
multiplicities. Removing these from the known positive type list on
the twice-pruned tree gives exactly the types of centres having at
least one zero child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def twoSides (s t : Side) := ordinaryTypes s + ordinaryTypes t

def tested (u y z a : ℚ) (s t : Side) : Uni :=
  scaledCore (n:=2) (sampleX u) (sampleX u) (C y) (C z) (sampleG y z a) s t

lemma tested_order {s t : Side} {u y z a R : ℚ} (h : bothLit s t)
    (hp : Test u y z a) (hs : 2^(zeroRows s).card < R) (ht : 2^(zeroRows t).card < R)
    (hg : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1)
    {p : Kind} (he : ∀ q ∈ twoSides s t, 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ tested u y z a s t = X^((twoSides s t).count p) * f := by
  obtain ⟨f,hf,ef⟩ := sample_product u y z _ _ he (zero_lt_one.trans hp.large) hp.zpos
  let w (b : Side) := restValue (sampleX u) (C y) (C z) (sampleG y z a) b
  have e : tested u y z a s t = C y * (sampleProduct u y z (twoSides s t) * (w s*w t)) := by
    rw [tested,positive_centres _ _ _ _ _ h.1 h.2,twoJoin,sampleProduct,twoSides,
      typeProduct_add]
    rw [←add_mul]
    rw [state_decomp,state_decomp]
    unfold w
    ring
  refine ⟨C y * (f * (w s*w t)),?_,?_⟩
  · rw [eval_mul,eval_C,eval_mul,eval_mul]
    exact mul_ne_zero (zero_lt_one.trans hp.large).ne'
      (mul_ne_zero hf (mul_ne_zero (sample_nonzero _ _ _ _ hp s hs hg)
        (sample_nonzero _ _ _ _ hp t ht hg)))
  rw [e,ef]
  ring

lemma twoSides_pos {s t : Side} (hl : Alive s) (hr : Alive t) (h : bothLit s t)
    {p : Kind} (hp : p ∈ twoSides s t) : 0 < p.1 ∧ 0 < p.2 :=
  (Multiset.mem_add.mp hp).elim (ordinary_positive hl h.1) (ordinary_positive hr h.2)

variable {s t u w : Side}

lemma count_type (m : Match s t u w) (h : bothLit s t) (p : Kind) (hp : p ∈ twoSides s t + twoSides u w) :
    (twoSides s t).count p = (twoSides u w).count p := by
  have h' : bothLit u w := (recognize m).mp h
  obtain ⟨hd,hk⟩ := (Multiset.mem_add.mp hp).elim
    (twoSides_pos m.left m.right h) (twoSides_pos m.left' m.right' h')
  let n := ((twoSides s t + twoSides u w).map Prod.snd).sum + 2
  let R : ℚ := 2 + 2^(zeroRows s).card + 2^(zeroRows t).card +
    2^(zeroRows u).card + 2^(zeroRows w).card
  have hn : 2 ≤ n := by unfold n; omega
  have bounds : 2 ≤ R ∧ 2^(zeroRows s).card < R ∧ 2^(zeroRows t).card < R ∧
      2^(zeroRows u).card < R ∧ 2^(zeroRows w).card < R := by
    have p (l : Side) : 0 < (2:ℚ)^(zeroRows l).card := by positivity
    unfold R
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [p s,p t,p u,p w]
  obtain ⟨hr,hs,ht,hu,hw⟩ := bounds
  have gr : 1 < R := by linarith
  have bound (q : Kind) (hq : q ∈ twoSides s t + twoSides u w) : q.2 < n := by
    have e := Multiset.le_sum_of_mem
      (show q.2 ∈ (twoSides s t + twoSides u w).map Prod.snd from
        Multiset.mem_map.mpr ⟨q,hq,rfl⟩)
    unfold n; omega
  have test := point_test hr hn hd hk
  have gap := point_gap gr n p
  obtain ⟨f,hf,ef⟩ := tested_order h test hs ht gap (p:=p)
    (fun q hq => point_zero_iff gr hd hk (bound p hp) (bound q (Multiset.mem_add.mpr (.inl hq))))
  obtain ⟨g,hg,eg⟩ := tested_order h' test hu hw gap (p:=p)
    (fun q hq => point_zero_iff gr hd hk (bound p hp) (bound q (Multiset.mem_add.mpr (.inr hq))))
  have e := m.core _ _ _ _ _ (sample_rule _ _ _ _ test (point_relation test.zsmall))
  unfold tested at ef eg
  rw [ef,eg] at e
  exact le_antisymm (exact_order hg e.symm) (exact_order hf e)

theorem ordinary_eq (m : Match s t u w) (h : bothLit s t) :
    twoSides s t = twoSides u w := by
  apply Multiset.ext.mpr
  intro p
  by_cases hp : p ∈ twoSides s t + twoSides u w
  · exact count_type m h p hp
  rw [Multiset.mem_add,not_or] at hp
  rw [Multiset.count_eq_zero.mpr hp.1,Multiset.count_eq_zero.mpr hp.2]

theorem affected_eq (m : Match s t u w) (h : bothLit s t) :
    affected s + affected t = affected u + affected w := by
  have e := positive_interior h
  have h' : bothLit u w := (recognize m).mp h
  rw [m.interior,positive_interior h',←twoSides,←twoSides,ordinary_eq m h] at e
  exact add_left_cancel e.symm

end D7.State

