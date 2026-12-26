import D7.ZeroPathProducts

/-!
# The pure double star with a short side

If either side has a single zero child no visibility hypothesis on a
centre is needed. Consequently the previous admissible graph families
also no longer require separate assumptions about the centre records.
-/

noncomputable section
open SimpleGraph
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

def ShortSide (s t : Trunk.Side) :=
  (zeroRows s).card = 1 ∨ (zeroRows t).card = 1

lemma pure_side_pos {w : Trunk.Side} (h : Pure.Bare w) (live : Alive w) :
    0 < (zeroRows w).card := by
  rw [←child_count_pure h.2]
  exact Multiset.card_pos.mpr live

lemma short_left (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1) :
    allChildren s t = allChildren u v := by
  have ht := pure_side_pos m.b m.toMatch.right
  by_cases h : (zeroRows t).card = 1
  · exact short_short m hs h
  exact short_long m hs (by omega)

theorem pure_short_aligned (m : Pure.Aligned s t u v) (h : ShortSide s t) :
    allChildren s t = allChildren u v := by
  rcases h with h|h
  · exact short_left m h
  exact (add_comm _ _).trans ((short_left (Pure.reverse m) h).trans (add_comm _ _))

theorem pure_short (m : Trunk.Match s t u v) (n : nu s t = 2) (hp : positive s + positive t = 0)
    (h : ShortSide s t) : allChildren s t = allChildren u v := by
  rcases Pure.align m n hp with e|e
  · exact pure_short_aligned e h
  exact (pure_short_aligned e h).trans (add_comm _ _)

theorem pure_larger (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hp : positive s + positive t = 0) (h : Pure.Admissible s t ∨ ShortSide s t) :
    allChildren s t = allChildren u v := by
  by_cases sh : ShortSide s t
  · exact pure_short m n hp sh
  have k := h.resolve_right sh
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using hp
  obtain ⟨sa,tb,_⟩ := (nu_two s t).mp n
  have l := pure_side_pos (w:=s) ⟨sa,a⟩ m.left
  have r := pure_side_pos (w:=t) ⟨tb,b⟩ m.right
  unfold ShortSide at sh
  have aa : Pure.Marked s := .inl (by rw [child_count_pure a];omega)
  have bb : Pure.Marked t := .inl (by rw [child_count_pure b];omega)
  exact Pure.extended_match m ⟨n,hp,aa,bb,k⟩

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_short_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0 ∧
      (Pure.Admissible p.s p.t ∨ ShortSide p.s p.t)) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,n,hp,k⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact pure_larger (observations hg hh hd e p q) n hp k

end D7.Zero
