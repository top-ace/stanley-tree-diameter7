import D7.FlatRecover
import D7.RowRecHigh

/-!
# What an unequal-profile comparison still has to rule out

The full monic data imply the weak moment input. If one factor has
already separated then both actual multisets are recovered. If neither
side is nonconstant, the factor separation itself is automatic.
-/
noncomputable section
namespace D7.Circle
open RowRec

variable {A B U V : Side}

lemma uniform_of (ha : 0<A.card) (pos : ∀ p ∈ profile A, 0<p) (h : ¬nonconstant A) :
    ∃ p, 0<p ∧ Flat A A.card p := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (show 0<(profile A).card by rw [profile_card];exact ha))
  refine ⟨p,pos p hp,Multiset.eq_replicate.mpr ⟨profile_card A,?_⟩⟩
  intro q hq
  by_contra e
  exact h ⟨q,hq,p,hp,e⟩

lemma recover_one (same : profile A=profile U) (ha : 0<A.card)
    (pos : ∀ p ∈ profile A, 0<p) (eq : G labels A=G labels U)
    (agg : ∀ p, (group A p).sum=(group U p).sum) (hn : A.map N=U.map N) : A=U := by
  by_cases h : nonconstant A
  · exact formal_nonconstant same h eq agg
  obtain ⟨p,hp,f⟩ := uniform_of ha pos h
  have g : Flat U A.card p := same.symm.trans f
  exact fixed_rest f g ha hp eq hn (by rw [←own_group f,←own_group g];exact agg p)

lemma both_flat (e : DifferentData A B U V) (a : ¬nonconstant A)
    (b : ¬nonconstant B) (hn : (A+B).map N=(U+V).map N) : A=U ∧ B=V := by
  have lo := e.nonempty
  have le := e.ordered
  have hi := lo.trans_le le
  obtain ⟨p,hp,f⟩ := uniform_of lo e.positiveA a
  obtain ⟨q,hq,g⟩ := uniform_of hi e.positiveB b
  have fu : Flat U A.card p := e.left.symm.trans f
  have gv : Flat V B.card q := e.right.symm.trans g
  by_cases h : 2≤B.card
  · have hd : q≠p ∨ A.card<B.card := by
      by_contra! bad
      have c := le_antisymm le bad.2
      exact e.distinct (f.trans (by rw [c,←bad.1]; exact g.symm))
    have prod := e.productEq
    rw [mul_comm,mul_comm (G labels U)] at prod
    rw [add_comm A,add_comm U] at hn
    have sum : (group (B+A) p).sum=(group (V+U) p).sum := by
      rw [group_add,group_add,Multiset.sum_add,Multiset.sum_add,e.labelsA,e.labelsB]
    exact (different g f gv fu h hq lo hp hd prod hn sum).symm
  have single {W X : Side} {r : ℕ} (w : Flat W 1 r) (x : Flat X 1 r)
      (hs : (group W r).sum=(group X r).sum) : W=X := by
    rw [own_group w,own_group x] at hs
    obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp (flat_card w)
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp (flat_card x)
    rw [hc,hd,Multiset.sum_singleton,Multiset.sum_singleton] at hs
    rw [hc,hd,hs]
  rw [show A.card=1 by omega] at f fu
  rw [show B.card=1 by omega] at g gv
  exact ⟨single f fu (e.labelsA p),single g gv (e.labelsB q)⟩

lemma given_factors (e : DifferentData A B U V) (hn : (A+B).map N=(U+V).map N)
    (eq : G labels A=G labels U ∧ G labels B=G labels V) : A=U ∧ B=V := by
  have hh := e.nonempty.trans_le e.ordered
  by_cases a : nonconstant A
  · have step := formal_nonconstant e.left a eq.1 e.labelsA
    rw [Multiset.map_add,Multiset.map_add,step] at hn
    exact ⟨step,recover_one e.right hh e.positiveB eq.2 e.labelsB (add_left_cancel hn)⟩
  by_cases b : nonconstant B
  · have step := formal_nonconstant e.right b eq.2 e.labelsB
    rw [Multiset.map_add,Multiset.map_add,step] at hn
    exact ⟨recover_one e.left e.nonempty e.positiveA eq.1 e.labelsA (add_right_cancel hn),step⟩
  exact both_flat e a b hn

lemma weak_from_N (hn : A.map N=U.map N) : Weak A U := by
  refine ⟨fun p _ => Inc.group_monic hn p,?_⟩
  have test : reciprocal∈tests 2 := by
    simpa [reciprocalPower,show (1:ℕ)<2 by decide, show
      reciprocalPower 1=reciprocal by funext i; simp [reciprocalPower]] using
      (test_power (p:=2) (i:=1) (by decide))
  have r := records_test (p:=2) (fun _ h => (Multiset.mem_filter.mp h).2.symm)
    (fun _ h => (Multiset.mem_filter.mp h).2.symm) (Inc.group_monic hn 2) test
  rw [rowMoment,rowMoment,r]

theorem remaining (e : DifferentData A B U V) (hn : (A+B).map N=(U+V).map N) :
    A=U ∧ B=V ∨ ((nonconstant A ∨ nonconstant B) ∧
      ∃ h, (h=2 ∨ h=3 ∨ h=4) ∧ ChangeOrder A B U V h) := by
  by_cases h : nonconstant A ∨ nonconstant B
  · rcases e.low_alternative (weak_from_N hn) with he|he
    · exact Or.inl (given_factors e hn he)
    exact Or.inr ⟨h,he⟩
  simp only [not_or] at h
  exact Or.inl (both_flat e h.1 h.2 hn)

end D7.Circle
