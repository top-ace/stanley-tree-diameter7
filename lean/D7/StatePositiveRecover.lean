import D7.StateSolo
import D7.QuietComplete

/-!
# Recovery of all child branches at two positive centres

An active opposite side leaves at most the minimum width of the
bare side unresolved. Its remaining rows follow from the monic
and merged records. Two quiet sides use the independent quiet-side
comparison. No orientation of the candidate is assumed.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u v : Side}

theorem Singular.active_recover (m : Singular s t u v) (h : positive t ≠ 0) :
    allChildren s t = allChildren u v := by
  obtain ⟨q,_,a,b⟩ := Quiet.minimum_width m.ds
  apply Quiet.single m (m.active_direct h) m.positive_tags q
  intro p hp hn
  rcases lt_or_gt_of_ne hn with lt|gt
  · exact m.smaller hp h (fun c hc => lt.trans_le (a c hc)) m.positive_tags
  exact m.larger h hp (fun g => b (fun c hc => gt.trans_le (g c hc)))

theorem Singular.recover (m : Singular s t u v) :
    allChildren s t = allChildren u v := by
  by_cases h : positive t=0
  · by_cases k : Trunk.leaves s=Trunk.leaves t
    · exact m.quiet_equal k h
    exact Quiet.recover m h k
  exact m.active_recover h

theorem bare_recover (m : Match s t u v) (h : bothLit s t) (k : effective s=0) :
    allChildren s t = allChildren u v := by
  by_cases e : zeroRows t=0
  · exact opposite_children m h (bare_parts k).2 e
  rcases singular_choice m h k e with a|a
  · exact a.recover
  exact a.recover.trans (add_comm _ _)

/-- If both original centre labels are positive, the ordinary cut
table determines the pooled multiset of labelled child branches. -/
theorem positive_recover (m : Match s t u v) (h : bothLit s t) :
    allChildren s t = allChildren u v := by
  by_cases a : effective s=0
  · exact bare_recover m h a
  by_cases b : effective t=0
  · exact (add_comm _ _).trans (bare_recover (Zero.exchange_left m) ⟨h.2,h.1⟩ b)
  exact regular_recover m h (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)

end D7.State
