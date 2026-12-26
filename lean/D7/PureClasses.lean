import D7.PureTotals
import D7.StarProduct
import D7.RowRecUnion

/-!
# Complete double-star families with no positive children

Membership in a family below is tested on the first tree alone. The
second tree is arbitrary. These results do not require that a side,
a terminal or its row be specified on the comparison tree.
-/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (group profile N)

lemma zero_row_pos {s : Side} {c : Row} (h : c ∈ zeroRows s) : 0<c.card := by
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp h
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma joint_pos {s t : Side} {c : Row} (h : c ∈ joint s t) : 0<c.card :=
  (Multiset.mem_add.mp h).elim zero_row_pos zero_row_pos

lemma small_group {A B : RowRec.Side} {p : ℕ} (pos : ∀ c ∈ A, 0<c.card)
    (hn : A.map N=B.map N) (sum : (group A p).sum=(group B p).sum)
    (small : (profile A).count p ≤ 2) : group A p = group B p := by
  have he := Inc.group_monic hn p
  have count := Inc.group_card_eq hn p
  rw [←RowRec.group_card] at small
  by_cases h : (group A p).card=0
  · rw [Multiset.card_eq_zero.mp h,Multiset.card_eq_zero.mp (count.symm.trans h)]
  by_cases one : (group A p).card=1
  · obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp one
    obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp (count.symm.trans one)
    rw [hc,hd] at sum ⊢
    simp only [Multiset.sum_singleton] at sum
    rw [sum]
  have two (W : RowRec.Side) (hw : W.card=2) : ∃ c d, W={c,d} := by
    obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero (show W≠0 by intro e; simp [e] at hw)
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem hc
    rw [hV,Multiset.card_cons] at hw
    obtain ⟨d,rfl⟩ := Multiset.card_eq_one.mp (show V.card=1 by omega)
    exact ⟨c,d,hV⟩
  obtain ⟨c,d,a⟩ := two (group A p) (by omega)
  obtain ⟨r,s,b⟩ := two (group B p) (by omega)
  have hc := Multiset.mem_filter.mp (show c ∈ group A p by rw [a]; simp)
  have hd := Multiset.mem_filter.mp (show d ∈ group A p by rw [a]; simp)
  rw [a,b] at he sum ⊢
  apply RowRec.two_rows (pos c hc.1) (hc.2.symm.trans hd.2)
  · simpa using sum
  simpa using he

def Thin (s t : Side) := ∀ p, (profile (joint s t)).count p ≤ 2
def MixedEqual (s t : Side) := widths s=widths t ∧ RowRec.nonconstant (zeroRows s)

variable {s t u v : Side}

lemma recover_thin (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : Thin s t) : joint s t=joint u v := by
  apply RowRec.groups_injective
  intro p
  exact small_group (fun _ e => joint_pos e) (N_eq m hs ht) (labels_eq m hs ht p) (h p)

lemma recover_equal (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : MixedEqual s t) : joint s t=joint u v := by
  have a : profile (zeroRows s)=profile (zeroRows t) := h.1
  have b : profile (zeroRows s)=profile (zeroRows u) := m.leftW
  have c : profile (zeroRows s)=profile (zeroRows v) := a.trans m.rightW
  have g := Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1
  have hsing (p : ℕ) (hp : (profile (zeroRows s)).count p=1) :
      group (joint s t) p=group (joint u v) p := by
    apply small_group (fun _ e => joint_pos e) (N_eq m hs ht) (labels_eq m hs ht p)
    rw [joint,RowRec.profile_add,Multiset.count_add,←a,hp]
  have hr := RowRec.equal_nonconstant a b c (widths_positive s) h.2 hsing g
  rcases hr with ⟨l,r⟩|⟨l,r⟩ <;> rw [joint,joint,l,r]
  exact add_comm _ _

lemma apply_joint (m : Aligned s t u v) (h : joint s t=joint u v) :
    allChildren s t=allChildren u v := by
  exact combine h (by rw [m.a.2,m.b.2,m.c.2,m.d.2])

structure Class (s t : Side) : Prop where
  branch : nu s t=2
  pure : positive s + positive t=0
  markA : Marked s
  markB : Marked t
  scope : Thin s t ∨ MixedEqual s t

theorem classified (m : Match s t u v) (h : Class s t) :
    allChildren s t=allChildren u v := by
  have step {x y : Side} (e : Aligned s t x y) : allChildren s t=allChildren x y := by
    apply apply_joint e
    exact h.scope.elim (recover_thin e h.markA h.markB) (recover_equal e h.markA h.markB)
  rcases align m h.branch h.pure with e|e
  · exact step e
  exact (step e).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem reconstruct (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H) (h : ∃ p : Geometry.Presentation G 2, Class p.s p.t) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact classified (observations hg hh hd e p q) hp

end D7.Pure
