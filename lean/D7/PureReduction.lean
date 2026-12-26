import D7.ZeroPureShort
import D7.RowRecLow

/-!
# Full different-profile recovery, and the one remaining pure comparison

A short side imposes no further hypothesis. Neither does a difference
of profiles. In the equal-profile case only disjoint constant profiles
of common width at least two and length at least two remain here.
-/
noncomputable section
open SimpleGraph
namespace D7.Pure
open Trunk
open RowRec (profile nonconstant)
open Circle (Flat Shared)

variable {s t u v : Side}

lemma different_long (m : Aligned s t u v) (hs : Marked s) (ht : Marked t)
    (h : widths s≠widths t) (le : (zeroRows s).card≤(zeroRows t).card) :
    allChildren s t=allChildren u v := by
  have e := inputs m hs ht h (Zero.pure_side_pos m.a m.toMatch.left) le
  have hn := N_eq m hs ht
  obtain ⟨a,b⟩ := Circle.given_factors e hn (e.separate (Circle.weak_from_N hn))
  exact apply_joint m (by rw [joint,joint,a,b])

def Exceptional (s t : Side) :=
  ∃ n p : ℕ, 2≤n ∧ 2≤p ∧ Flat (zeroRows s) n p ∧ Flat (zeroRows t) n p ∧
    ¬Shared (zeroRows s) (zeroRows t)

lemma single_width {A B : RowRec.Side} (e : profile A=profile B)
    (h : ∀ c ∈ A, c.card=1) (a : (RowRec.group A 1).sum=(RowRec.group B 1).sum) :
    A=B := by
  have k (c : Row) (hc : c∈B) : c.card=1 := by
    have l : c.card∈profile A := e.symm ▸ Multiset.mem_map_of_mem Multiset.card hc
    obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp l
    exact he.symm.trans (h d hd)
  have ga : RowRec.group A 1=A := Multiset.filter_eq_self.mpr (fun _ hi => (h _ hi).symm)
  have gb : RowRec.group B 1=B := Multiset.filter_eq_self.mpr (fun _ hi => (k _ hi).symm)
  rw [ga,gb] at a
  rw [←RowRec.singles_sum A h,←RowRec.singles_sum B k,a]

theorem pure_except (m : Aligned s t u v) (h : ¬Exceptional s t) :
    allChildren s t=allChildren u v := by
  by_cases sh : Zero.ShortSide s t
  · exact Zero.pure_short_aligned m sh
  have l := Zero.pure_side_pos m.a m.toMatch.left
  have r := Zero.pure_side_pos m.b m.toMatch.right
  unfold Zero.ShortSide at sh
  have a : Marked s := .inl (by rw [Zero.child_count_pure m.a.2];omega)
  have b : Marked t := .inl (by rw [Zero.child_count_pure m.b.2];omega)
  by_cases eq : widths s=widths t
  · apply apply_joint m
    by_cases irr : nonconstant (zeroRows s)
    · exact recover_equal m a b ⟨eq,irr⟩
    obtain ⟨p,hp,fs⟩ := Circle.uniform_of l (widths_positive s) irr
    have ft : Flat (zeroRows t) (zeroRows s).card p := eq.symm.trans fs
    by_cases sm : p=1
    · subst p
      apply single_width _ _ (labels_eq m a b 1)
      · rw [joint,joint,RowRec.profile_add,RowRec.profile_add]
        exact congrArg₂ (· + ·) m.leftW m.rightW
      intro c hc
      exact (Multiset.mem_add.mp hc).elim (Circle.width_of fs) (Circle.width_of ft)
    apply shared_recovery m a b eq l
    by_contra miss
    exact h ⟨_,p,by omega,by omega,fs,ft,miss⟩
  rcases le_total (zeroRows s).card (zeroRows t).card with le|le
  · exact different_long m a b eq le
  exact (add_comm _ _).trans ((different_long (reverse m) b a (Ne.symm eq) le).trans (add_comm _ _))

theorem almost (m : Match s t u v) (n : nu s t=2)
    (z : positive s+positive t=0) (h : ¬Exceptional s t) :
    allChildren s t=allChildren u v := by
  rcases align m n z with e|e
  · exact pure_except e h
  exact (pure_except e h).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0 ∧
      ¬Exceptional p.s p.t) : Nonempty (G ≃g H) := by
  obtain ⟨p,n,z,k⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact almost (observations hg hh hd e p q) n z k

end D7.Pure
