import D7.StateSingular

/-!
# The singular case with equal original centre labels

The head intervals remove the ambiguity of the surviving direct
terminal list when neither centre has a positive child. Together
with the unmerged proportion argument this deals with all zero
children, including the case of two bare centres.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N form curve)

variable {s t u w : Side}

lemma Singular.labels (m : Singular s t u w) :
    ({Trunk.leaves s,Trunk.leaves t} : Row) = {Trunk.leaves u,Trunk.leaves w} := by
  have h := congrArg (Multiset.map Prod.snd) m.heads
  rw [centres,centres,Multiset.map_add,Multiset.map_add,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.singleton_add,Multiset.singleton_add] at h
  exact h

lemma Singular.labels_same (m : Singular s t u w) (k : Trunk.leaves s=Trunk.leaves t) :
    Trunk.leaves s=Trunk.leaves u ∧ Trunk.leaves s=Trunk.leaves w := by
  have l := m.labels
  rw [←k] at l
  have a : Trunk.leaves u ∈ ({Trunk.leaves s,Trunk.leaves s} : Row) := by rw [l];simp
  have b : Trunk.leaves w ∈ ({Trunk.leaves s,Trunk.leaves s} : Row) := by rw [l];simp
  exact ⟨by simpa using (show Trunk.leaves u=Trunk.leaves s by simpa using a).symm,
    by simpa using (show Trunk.leaves w=Trunk.leaves s by simpa using b).symm⟩

lemma span_form (a b : Row) : form curve (a+b) = form curve a + form curve b := by
  simp [form]

lemma Singular.span_sum (m : Singular s t u w)
    (k : spanCost (Trunk.leaves s) (zeroRows s).card + spanCost (Trunk.leaves t) (zeroRows t).card =
      spanCost (Trunk.leaves u) (zeroRows u).card + spanCost (Trunk.leaves w) (zeroRows w).card) :
    (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum := by
  have h := span_total m.compare m.lit
  unfold spanValue at h
  rw [add_add_add_comm,add_add_add_comm (form curve (zeroRows u).sum),k] at h
  apply RowRec.curve_injective
  rw [span_form,span_form]
  exact add_right_cancel h

lemma quiet_count {v : Side} (a : positive v=0) : (Trunk.children v).card=(zeroRows v).card := by
  rw [zero_child_count,zero_widths,a,Multiset.card_zero,add_zero]

lemma Singular.quiet_sum (m : Singular s t u w)
    (a : Trunk.leaves s=Trunk.leaves t) (p : positive t=0) :
    (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum := by
  obtain ⟨b,c⟩ := m.labels_same a
  have e : (Trunk.children s).card ::ₘ ({(Trunk.children t).card} : Row) =
      (Trunk.children u).card ::ₘ {(Trunk.children w).card} := branch_counts m.compare
  have g := congrArg (fun l => (l.map (spanCost (Trunk.leaves s))).sum) e
  apply m.span_sum
  rw [←a,←b,←c]
  simpa only [Multiset.map_cons,Multiset.map_singleton,Multiset.sum_cons,Multiset.sum_singleton,
    quiet_count (bare_parts m.es).2,quiet_count (bare_parts m.eu).2,
    quiet_count p,quiet_count (m.quiet p)] using g

lemma Singular.direct_quiet (m : Singular s t u w) (p : positive t=0)
    (k : (zeroRows s).sum+(zeroRows t).sum=(zeroRows u).sum+(zeroRows w).sum) :
    direct t=direct w := by
  have e := m.terminal_sum
  simp only [unpadded,p,m.quiet p,k,Multiset.map_zero,Multiset.sum_zero,zero_add,
    add_right_inj] at e
  exact e

theorem Singular.quiet_equal (m : Singular s t u w)
    (a : Trunk.leaves s=Trunk.leaves t) (p : positive t=0) : allChildren s t=allChildren u w := by
  obtain ⟨b,c⟩ := m.labels_same a
  have d := m.direct_quiet p (m.quiet_sum a p)
  have e := m.dark_monic d (by simp [unpadded,p,m.quiet p])
  exact m.finish (same_head_dark m.compare m.lit a b c e) (p.trans (m.quiet p).symm)

theorem quiet_equal_heads (m : Match s t u w) (h : bothLit s t)
    (hs : positive s=0) (ht : positive t=0) (d : Trunk.leaves s=Trunk.leaves t) :
    allChildren s t=allChildren u w := by
  have aux {s t : Side} (k : Match s t u w) (h : bothLit s t)
      (a : effective s=0) (b : positive t=0) (e : Trunk.leaves s=Trunk.leaves t) :
      allChildren s t=allChildren u w := by
    rcases singular_choice k h a (fun n => active_free k.right n b) with g|g
    · exact g.quiet_equal e b
    exact (g.quiet_equal e b).trans (add_comm _ _)
  by_cases a : effective s=0
  · exact aux m h a ht d
  by_cases b : effective t=0
  · exact (add_comm _ _).trans (aux (Zero.exchange_left m) ⟨h.2,h.1⟩ b hs d.symm)
  exact regular_recover m h (Nat.pos_of_ne_zero a) (Nat.pos_of_ne_zero b)

end D7.State
