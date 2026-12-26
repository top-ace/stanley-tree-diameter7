import D7.RowRecPure
import D7.ZeroEdgeInputs
import D7.CoreDelta

/-!
# Placing zero rows when their union is known

The mixed comparison supplies the actual union. For distinct profiles
this fixes the sides. At equal profiles a simultaneous reversal of the
two zero-row collections can remain, independently of the type lists.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows widths widths_positive nu)
open Circle (Flat flat_card own_group)
open D7.Zero (Oriented)

variable {A B U V : Side}

lemma placed_different (ha : profile A=profile U) (hb : profile B=profile V)
    (posA : ∀ p∈profile A, 0<p) (posB : ∀ p∈profile B, 0<p)
    (ca : 0<A.card) (cb : 0<B.card)
    (la : ∀ p, (group A p).sum=(group U p).sum)
    (lb : ∀ p, (group B p).sum=(group V p).sum)
    (pool : A+B=U+V) (diff : profile A≠profile B)
    (prod : G labels A*G labels B=G labels U*G labels V) : A=U ∧ B=V := by
  rcases le_total A.card B.card with lt|lt
  · have e : DifferentData A B U V := ⟨ha,hb,diff,posA,posB,ca,lt,la,lb,prod⟩
    have recs := congrArg (Multiset.map N) pool
    exact Circle.given_factors e recs (e.separate (Circle.weak_from_N recs))
  rw [add_comm A,add_comm U] at pool
  rw [mul_comm,mul_comm (G labels U)] at prod
  have e : DifferentData B A V U := ⟨hb,ha,diff.symm,posB,posA,cb,lt,lb,la,prod⟩
  have recs := congrArg (Multiset.map N) pool
  exact (Circle.given_factors e recs (e.separate (Circle.weak_from_N recs))).symm

lemma flat_swap {n p : ℕ} (ha : Flat A n p) (hu : Flat U n p) (hv : Flat V n p)
    (hm : 2≤n) (hp : 0<p) (pool : A+B=U+V)
    (eq : G labels A=G labels U) : (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases yes : A=U
  · subst U
    exact .inl ⟨rfl,add_left_cancel pool⟩
  have le : A≤V := by
    apply Multiset.le_iff_count.mpr
    intro c
    by_cases hc : c∈A
    · have miss : c∉U := fun k => Circle.disjoint ha hu hm hp eq yes
        ⟨N c,Multiset.mem_map_of_mem _ hc,Multiset.mem_map_of_mem _ k⟩
      have e := congrArg (Multiset.count c) pool
      rw [Multiset.count_add,Multiset.count_add,Multiset.count_eq_zero.mpr miss] at e
      omega
    rw [Multiset.count_eq_zero.mpr hc]
    exact Nat.zero_le _
  have same : A=V := Multiset.eq_of_le_of_card_le le (by rw [flat_card ha,flat_card hv])
  rw [same,add_comm U] at pool
  exact .inr ⟨same,add_left_cancel pool⟩

lemma placed_equal (ha : profile A=profile U) (hb : profile B=profile V)
    (posA : ∀ p∈profile A, 0<p) (ca : 0<A.card)
    (la : ∀ p, (group A p).sum=(group U p).sum)
    (pool : A+B=U+V) (same : profile A=profile B)
    (prod : G labels A*G labels B=G labels U*G labels V) :
    (A=U ∧ B=V) ∨ (A=V ∧ B=U) := by
  by_cases non : nonconstant A
  · exact equal_nonconstant same ha (same.trans hb) posA non (fun _ _ => by rw [pool]) prod
  obtain ⟨p,hp,a⟩ := Circle.uniform_of ca posA non
  have u : Flat U A.card p := ha.symm.trans a
  have v : Flat V A.card p := (same.trans hb).symm.trans a
  by_cases big : 2≤A.card
  · rcases Circle.same_factors a u v big hp prod with left|right
    · exact flat_swap a u v big hp pool left.1
    rw [add_comm U] at pool
    exact (flat_swap a v u big hp pool right.1).symm
  have e : A.card=1 := by omega
  have h := la p
  rw [own_group a,own_group u] at h
  obtain ⟨c,k⟩ := Multiset.card_eq_one.mp e
  obtain ⟨d,l⟩ := Multiset.card_eq_one.mp ((flat_card u).trans e)
  rw [k,l,Multiset.sum_singleton,Multiset.sum_singleton] at h
  have he : A=U := by rw [k,l,h]
  rw [he] at pool
  exact .inl ⟨he,add_left_cancel pool⟩

variable {s t u v : Trunk.Side}

lemma two_nonempty (h : nu s t=2) :
    0<(zeroRows s).card ∧ 0<(zeroRows t).card := by
  obtain ⟨_,_,a,b⟩ := (Trunk.nu_two s t).mp h
  exact ⟨Multiset.card_pos.mpr (fun e => a (by simp [widths,e])),
    Multiset.card_pos.mpr (fun e => b (by simp [widths,e]))⟩

theorem oriented_placement (e : Trunk.Match s t u v) (h : nu s t=2) (o : Oriented s t u v) :
    (zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v) ∨
    (widths s=widths t ∧ zeroRows s=zeroRows v ∧ zeroRows t=zeroRows u) := by
  obtain ⟨ca,cb⟩ := two_nonempty h
  have g := Hub.bare_product labels e o.left.1 o.left.2 o.right.1 o.right.2
  by_cases same : widths s=widths t
  · exact (placed_equal o.sizesA o.sizesB (widths_positive s) ca o.first.2 o.rows same g).imp_right
      (And.intro same)
  exact .inl (placed_different o.sizesA o.sizesB (widths_positive s) (widths_positive t)
    ca cb o.first.2 o.second.2 o.rows same g)

end D7.RowRec
