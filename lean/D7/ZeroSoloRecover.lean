import D7.ZeroSoloExtra

/-!
# Complete recovery with exactly one positive child

After subtraction of the additional leading terms, the passive half
is either detected or has no direct terminals and only one zero child.
Both alternatives determine the full zero-row pool. The positive child
was already read from the typed edge table.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma solitary_clean (a : positive t=0) (h : (zeroRows t).card=1) (r : direct t=0) :
    CleanSide t := by
  intro x
  simp [adjustment,a,State.effective,r,h]

theorem SoloMatch.rows (e : SoloMatch s t u v) (h : widths t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have ht := Multiset.card_pos.mpr h
  rw [zero_widths] at ht
  have he : direct t=0 ↔ direct v=0 := by
    rw [←Multiset.card_eq_zero,←Multiset.card_eq_zero,e.directB]
  by_cases nt : 1 < (zeroRows t).card ∨ direct t ≠ 0
  · have nv : 1 < (zeroRows v).card ∨ direct v ≠ 0 := by
      exact nt.imp (fun h => h.trans_eq e.darkB) (mt he.mpr)
    obtain ⟨l,r,_⟩ := e.mass_pair.corrected e.lhs.active e.rhs.active
      ⟨e.lhs.other,ht,nt⟩ ⟨e.rhs.other,ht.trans_eq e.darkB,nv⟩ e.width
    rw [l,r]
  have hd : direct t=0 := not_not.mp (fun hn => nt (.inr hn))
  have hs : (zeroRows t).card=1 := by omega
  exact e.mass_pair.clean_rows ⟨clean_lit e.lhs.active,solitary_clean e.lhs.other hs hd⟩
    ⟨clean_lit e.rhs.active,solitary_clean e.rhs.other (e.darkB.symm.trans hs) (he.mp hd)⟩

theorem SoloMatch.children_eq (e : SoloMatch s t u v) (h : widths t ≠ 0) :
    allChildren s t = allChildren u v :=
  Trunk.combine (e.rows h) (by rw [e.child,e.lhs.other,e.rhs.other])

theorem Solo.recover (h : Solo s t) (m : Trunk.Match s t u v) (n : nu s t=2) :
    allChildren s t=allChildren u v := by
  have k := (nu_two s t).mp n
  have j := (bright_count m n).symm.trans h.count
  rcases solo_cases j with l|r
  · exact (solo_match m n h l).children_eq k.2.2.2
  rw [show allChildren u v=allChildren v u from add_comm _ _]
  exact (solo_match (exchange_right m) n h r).children_eq k.2.2.2

theorem solo_children (m : Trunk.Match s t u v) (n : nu s t=2) (h : countBright s t=1) :
    allChildren s t=allChildren u v := by
  rcases solo_cases h with a|b
  · exact a.recover m n
  rw [show allChildren s t=allChildren t s from add_comm _ _]
  exact b.recover (exchange_left m) ((exchange_left m).nu_eq.trans (m.nu_eq.symm.trans n))

theorem solo_alignment (m : Trunk.Match s t u v) (n : nu s t=2) (h : countBright s t=1) :
    s=u ∧ t=v ∨ s=v ∧ t=u := m.alignment (solo_children m n h)

theorem mixed_all_totals (m : Trunk.Match s t u v) (n : nu s t=2) (h : 0 < countBright s t) :
    MixedTotals s t u v := by
  by_cases k : 2 ≤ countBright s t
  · exact mixed_totals m n k
  rcases solo_alignment m n (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  exact ⟨add_comm _ _,add_comm _ _⟩

theorem mixed_all_good (m : Trunk.Match s t u v) (n : nu s t=2) (h : 0 < countBright s t) :
    BrightGood s t u v := by
  by_cases k : 2 ≤ countBright s t
  · exact mixed_good m n k
  rcases solo_alignment m n (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  rw [BrightGood,add_comm (Deck.bright s)]
  exact ⟨rfl,rfl⟩

end D7.Zero
