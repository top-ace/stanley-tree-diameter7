import D7.ZeroSplitRecover
import D7.WeightedForest

/-!
# Splitting aggregates on distinguishable sides

The sole inputs beyond the ordinary cut-table comparison are the
oriented weighted zero forest and the combined aggregates. If there
are no positive children the terminal-neighbour total follows from
the same grouped data and the original type profile.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

def DistinctSides (s t : Trunk.Side) := degree s ≠ degree t ∨ widths s ≠ widths t

lemma align_from_double (m : Trunk.Match s t u v) (h : nu s t = 2) :
    Aligned s t u v ∨ Aligned s t v u := by
  obtain ⟨a,b,c,d⟩ := m.both_bare h
  rcases m.double h with ⟨e,f,g,k⟩|⟨e,f,g,k⟩
  · exact .inl ⟨⟨a,b⟩,⟨c,d⟩,e,f,g,k⟩
  exact .inr ⟨⟨a,b⟩,⟨d,c⟩,e,f,g,k⟩

lemma formal_distinct (ne : DistinctSides s t) :
    centreW formalY formalA s t ≠ centreW formalY formalA t s := by
  let _ := label_char_zero
  intro h
  obtain ⟨a,b⟩ := (centre_equal_iff formalZ_ne s t).mp h
  exact ne.elim (fun e => e a) (fun e => e b)

theorem first_split (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (heads : centreSum formalY labelZ s + centreSum formalY labelZ t =
      centreSum formalY labelZ u + centreSum formalY labelZ v) :
    SideData s u ∧ SideData t v := by
  obtain ⟨a,b⟩ := residual_eq_of_total formalY labelZ formalA m e
    (varY_ne _) (varY_ne_one _) (tilt_condition formalZ_ne) (formal_shares formalZ)
    heads (combined_rows labelZ rows) (formal_distinct ne)
  exact ⟨side_from_residual e.sizesA a,side_from_residual e.sizesB b⟩

theorem split_asymmetric (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    SideData s u ∧ SideData t v :=
  first_split m e ne rows (neighbours_total _ _ heads)

lemma no_lit_sum {K : Type} [Field K] (y z : K) (h : positive s = 0) :
    commonSum y z s = rowWeight z (fun _ => 1) s + centreSum y z s := by
  have he : tips s = (zeroRows s).sum := by
    rw [tips_eq,← split_children,h,add_zero,Multiset.map_map]
    simp
  have all (A : Multiset Row) : (A.map (labelSum z)).sum = labelSum z A.sum := by
    induction A using Multiset.induction_on with
    | empty => simp [labelSum]
    | cons a A ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add]
  rw [commonSum,centreSum,rowWeight]
  unfold baseSum
  rw [Multiset.sum_map_add]
  have k := all (s.map row)
  rw [Multiset.map_map] at k
  change _ = labelSum z (tips s) at k
  rw [he] at k
  simp only [one_mul]
  exact congrArg (· + (s.map (posMark y z)).sum) (k.trans (all _).symm)

lemma aligned_centres (e : Aligned s t u v) : centres s t = centres u v := by
  have a : centreType s = centreType u := Prod.ext e.headA (e.left.1.trans e.right.1.symm)
  have b : centreType t = centreType v := Prod.ext e.headB (e.left.2.trans e.right.2.symm)
  rw [centres,centres,a,b]

lemma no_lit_transfer (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : positive s + positive t = 0) : positive u = 0 ∧ positive v = 0 := by
  have hp := m.positive_types (aligned_centres e)
  rw [h,Multiset.map_zero] at hp
  have eq := Multiset.map_eq_zero.mp hp.symm
  simpa using eq

lemma no_lit_heads {K : Type} [Field K] (y z : K) (m : Trunk.Match s t u v)
    (e : Aligned s t u v) (rows : Combined s t u v) (h : positive s + positive t = 0) :
    centreSum y z s + centreSum y z t = centreSum y z u + centreSum y z v := by
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨c,d⟩ := no_lit_transfer m e h
  have he := congrArg (typeSum y z) m.types
  rw [type_sum_add,type_sum_add,common_profile y z e.left.1,common_profile y z e.left.2,
    common_profile y z e.right.1,common_profile y z e.right.2,
    no_lit_sum y z a,no_lit_sum y z b,no_lit_sum y z c,no_lit_sum y z d] at he
  linear_combination he - combined_rows z rows (fun _ => 1)

lemma direct_of_data (h : SideData s u) (hs : positive s = 0) (hu : positive u = 0) :
    direct s = direct u := by
  have e := h.1
  rw [neighbours_parts,neighbours_parts,hs,hu,Multiset.map_zero,add_zero,add_zero] at e
  exact Multiset.map_injective tipType_inj e

/-- Form of the result directly usable by the zero-row recovery:
the two direct terminal lists and the two size-by-size row sums. -/
theorem split_no_positive (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (ne : DistinctSides s t) (rows : Combined s t u v)
    (h : positive s + positive t = 0) :
    direct s = direct u ∧ direct t = direct v ∧
      (∀ p, (RowRec.group (zeroRows s) p).sum = (RowRec.group (zeroRows u) p).sum) ∧
      (∀ p, (RowRec.group (zeroRows t) p).sum = (RowRec.group (zeroRows v) p).sum) := by
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨c,d⟩ := no_lit_transfer m e h
  obtain ⟨l,r⟩ := first_split m e ne rows (no_lit_heads _ _ m e rows h)
  exact ⟨direct_of_data l a c,direct_of_data r b d,l.2,r.2⟩

end D7.Zero
