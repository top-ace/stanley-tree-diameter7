import D7.ZeroBareInputs
import D7.RecoveredChildren

/-!
# Reconstruction of a single zero star with at least two positive children

Both sides may have positive children, or they may all be attached to
the distinguished leaf. An isolated centre in the two-centre model
means that it has no zero child; it may have arbitrarily many positive
neighbours.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma isolated_by_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (le : zeroRows s=zeroRows u) (ri : zeroRows t=zeroRows v)
    (hs : widths s ≠ 0) (ht : widths t=0) : allChildren s t=allChildren u v := by
  obtain ⟨a,b⟩ := bare_star_neighbours m e le ri hs ht
  have k := good_from_neighbours m e a.1 b.1
  have f : Seat.Fixed s u := ⟨e.left.1.trans e.right.1.symm,le⟩
  have g : Seat.Fixed t v := ⟨e.left.2.trans e.right.2.symm,ri⟩
  have h : Seat.Isolated t := ⟨e.left.2,State.width_empty ht⟩
  have r : Seat.Ready s := .inr (fun hz => hs (by simp [widths,hz]))
  have q : BrightGood t s v u := by
    rw [BrightGood,add_comm (Deck.bright t),add_comm (Deck.bright v)]
    exact k
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact Seat.isolated_children (exchange_left (exchange_right m)) g f h r q b.1 a.1

theorem BareStar.children_two (m : BareStar s t u v) (h : 2 ≤ countBright s t) :
    allChildren s t=allChildren u v := by
  have le := m.rows h
  have ri := (State.width_empty m.short).trans (State.width_empty m.short').symm
  exact isolated_by_rows m.compare (m.align_of_row le) le ri m.long m.short

theorem BareMatch.star_children_two (m : BareMatch s t u v) (hs : widths s ≠ 0)
    (ht : widths t=0) (h : 2 ≤ countBright s t) : allChildren s t=allChildren u v := by
  rcases m.orient_star hs ht with a|b
  · exact a.children_two h
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact b.children_two h

theorem stars_two_children (m : Trunk.Match s t u v) (p : BarePair s t)
    (n : nu s t=1) (hs : widths s ≠ 0 ∨ widths t ≠ 0) (h : 2 ≤ countBright s t) :
    allChildren s t=allChildren u v := by
  have k : BareMatch s t u v := ⟨m,p,(star_centre_count m n).mp p⟩
  have no : ¬(widths s≠0 ∧ widths t≠0) := by
    intro h
    have h2 := (nu_two s t).mpr ⟨p.1,p.2,h⟩
    omega
  rcases hs with l|r
  · exact k.star_children_two l (not_not.mp (fun h => no ⟨l,h⟩)) h
  rw [show allChildren s t=allChildren t s from add_comm _ _,
    show allChildren u v=allChildren v u from add_comm _ _]
  exact k.flip.star_children_two r (not_not.mp (fun h => no ⟨h,r⟩))
    (by rwa [countBright,add_comm])

end D7.Zero
