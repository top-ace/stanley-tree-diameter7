import D7.Separated
import D7.ZeroSplitFirst

/-! # Directly attaching the unequal-profile obstruction to the graph data -/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant DifferentData ChangeOrder)

variable {s t u v : Side}

lemma to_zero (m : Aligned s t u v) : Zero.Aligned s t u v :=
  ⟨⟨m.a.1,m.b.1⟩,⟨m.c.1,m.d.1⟩,m.ds,m.dt,m.leftW,m.rightW⟩

lemma reverse (m : Aligned s t u v) : Aligned t s v u :=
  ⟨Zero.exchange_left (Zero.exchange_right m.toMatch),m.b,m.a,m.d,m.c,
    m.dt,m.ds,m.rightW,m.leftW⟩

lemma inputs (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) :
    DifferentData (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v) := by
  obtain ⟨_,_,l,r⟩ := Zero.split_no_positive m.toMatch (to_zero m) (.inr h)
    (labels_eq m hs ht) (by rw [m.a.2,m.b.2,zero_add])
  exact ⟨m.leftW,m.rightW,h,widths_positive s,widths_positive t,pos,le,l,r,
    Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1⟩

def Risks (s t : Side) (p : ℕ) :=
  2≤p ∧ (3≤(widths s).count p ∨ (2≤(widths s).count p ∧ 2≤(widths t).count p))

structure Obstruction (s t u v : Side) (h : ℕ) : Prop where
  data : DifferentData (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v)
  unsigned : RowRec.Weak (joint s t) (joint u v)
  irregular : nonconstant (zeroRows s) ∨ nonconstant (zeroRows t)
  order : h=2 ∨ h=3 ∨ h=4
  change : ChangeOrder (zeroRows s) (zeroRows t) (zeroRows u) (zeroRows v) h
  risk : ∃ p, Risks s t p

theorem distinct_reduction (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) :
    (zeroRows s=zeroRows u ∧ zeroRows t=zeroRows v) ∨
      ∃ k, Obstruction s t u v k := by
  have e := inputs m hs ht h pos le
  have hn := N_eq m hs ht
  rcases Circle.remaining e hn with done|⟨ir,k,hk,o⟩
  · exact Or.inl done
  have w := Circle.weak_from_N hn
  refine Or.inr ⟨k,e,w,ir,hk,o,?_⟩
  have f := e.family o
  obtain ⟨p,hp⟩ := f.moving_left
  refine ⟨p,(RowRec.activated o.lower e.positiveA o.lowA hp).1,?_⟩
  by_cases b : k≤(widths t).count p
  · exact Or.inr ⟨o.lower.trans (RowRec.moving_cost (fun z => (f.valid z).left) hp),o.lower.trans b⟩
  have same := RowRec.short_group e.right o.lowB (lt_of_not_ge b)
  exact Or.inl (Nat.succ_le_of_lt (o.lower.trans_lt
    (RowRec.isolated o.lower e.positiveA e.left o.lowA w same hp).1))

def Low (s t : Side) :=
  (zeroRows s).card≤2 ∨ (¬nonconstant (zeroRows s) ∧ ¬nonconstant (zeroRows t)) ∨
    (∀ p, ¬Risks s t p)

theorem distinct_low (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (pos : 0<(zeroRows s).card)
    (le : (zeroRows s).card≤(zeroRows t).card) (lo : Low s t) :
    allChildren s t=allChildren u v := by
  rcases distinct_reduction m hs ht h pos le with ⟨a,b⟩|⟨k,r⟩
  · exact apply_joint m (by rw [joint,joint,a,b])
  exfalso
  rcases lo with small|⟨na,nb⟩|low
  · exact r.change.upper.not_ge (small.trans r.change.lower)
  · exact r.irregular.elim na nb
  obtain ⟨p,hp⟩ := r.risk
  exact low p hp

end D7.Pure
