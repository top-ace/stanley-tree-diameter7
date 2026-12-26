import D7.StateSqueeze
import D7.ZeroIncRecover

/-!
# Recognizing positive centres, from the original cut comparison

The mixed first variation forces a strict increase of the terminal
label sum if a positive child replaces a centre. The first surviving
coefficient at a vanished centre factor rules this out. This argument
does not require a separate analysis of the two final small cases.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {j : Tag}

lemma alternative_flip (h : Alternative s t u w j) : Alternative t s u w j :=
  ⟨Zero.exchange_left h.compare,h.right,h.left,h.gone,h.free,h.kept,
    h.second,h.first,h.single,h.lone⟩

theorem no_replacement (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (hu : Trunk.leaves u = 0) (hd : widths u = 0) (hw : Trunk.leaves w ≠ 0) : False := by
  obtain ⟨j,h⟩ := alternative_of_match m hs ht hu hd hw
  rcases one_direct_empty h with h₁|h₂
  · exact replacement_impossible h h₁
  exact replacement_impossible (alternative_flip h) h₂

lemma both_positive (m : Match s t u w)
    (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    Trunk.leaves u ≠ 0 ∧ Trunk.leaves w ≠ 0 := by
  have h := (Zero.free_iff s t).mp (.inl ⟨hs,ht⟩)
  rw [m.nu_eq] at h
  rcases (Zero.free_iff u w).mpr h with h|⟨hu,hd,hw⟩|⟨hw,hd,hu⟩
  · exact h
  · exact (no_replacement m hs ht hu hd hw).elim
  exact (no_replacement (Zero.exchange_right m) hs ht hw hd hu).elim

theorem recognize (m : Match s t u w) :
    (Trunk.leaves s ≠ 0 ∧ Trunk.leaves t ≠ 0) ↔
    (Trunk.leaves u ≠ 0 ∧ Trunk.leaves w ≠ 0) :=
  ⟨fun h => both_positive m h.1 h.2,fun h => both_positive m.symm h.1 h.2⟩

theorem bare_iff (m : Match s t u w) : Zero.BarePair s t ↔ Zero.BarePair u w := by
  rcases nu_cases s t with h|h|h
  · have e := m.nu_eq.symm.trans h
    have a := ((nu_zero s t).mp h).1
    have b := ((nu_zero u w).mp e).1
    exact iff_of_false (fun c => a.elim (· c.1) (· c.2)) (fun c => b.elim (· c.1) (· c.2))
  · exact Zero.star_centre_count m h
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  exact iff_of_true ⟨a,b⟩ ⟨c,d⟩

def sameStatus (s u : Side) : Prop := Trunk.leaves s = 0 ↔ Trunk.leaves u = 0

theorem centre_status (m : Match s t u w) :
    sameStatus s u ∧ sameStatus t w ∨ sameStatus s w ∧ sameStatus t u := by
  have a := recognize m
  have b := bare_iff m
  unfold Zero.BarePair at b
  unfold sameStatus
  simp only [ne_eq] at a
  tauto

end D7.State

