import D7.PeelSplitPositive
import D7.Matching

/-!
# No extra input for the two peeling cases

An empty zero-edge set on the first tree forces the same on the second.
A single weighted edge is transported, with its isolated vertices, by
the normal-form comparison. Its position and possible orientation are
then read using the layer calculation, without supplying the endpoint
weights or the sum of isolate weights on the second tree.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {e f : Placement}

lemma free_iff (s t : Trunk.Side) : NoZeroEdge s t ↔ nu s t = 0 := by
  rw [nu_zero,NoZeroEdge]
  by_cases a : leaves s = 0 <;> by_cases b : leaves t = 0 <;> simp [a,b]

theorem independent_components (m : Trunk.Match s t u v) (h : nu s t = 0) :
    nu u v = 0 ∧
    positiveForest s t = positiveForest u v ∧
    (positiveParts s t).map partCuts = (positiveParts u v).map partCuts ∧
    (positiveParts s t).map partDiameter = (positiveParts u v).map partDiameter := by
  have k := m.nu_eq.symm.trans h
  have a := (free_iff s t).mpr h
  have b := (free_iff u v).mpr k
  exact ⟨k,positive_recover m a b,recover_component_cuts m a b,recover_diameters m a b⟩

lemma edge_config (h : OneZeroEdge s t e) :
    ∃ a p : ℕ, configuration s t = .single (isolates e) a {p} ∧ endpoints e = {a,p} := by
  cases h with
  | central hs ht hm hn =>
    refine ⟨degree t,degree s,?_,?_⟩
    · simp [configuration,twoHeads,hs,ht,hm,hn,isolates]
    exact Multiset.cons_swap _ _ 0
  | left hs hm ht =>
    refine ⟨degree s,_,?_,rfl⟩
    simp [configuration,onlyStar,hs,hm,ht,isolates]
  | right hs hm ht =>
    refine ⟨degree t,_,?_,rfl⟩
    simp [configuration,onlyStar,hs,hm,ht,isolates]

lemma config_edge {a p : ℕ} {I : Weights} (h : configuration s t = .single I a {p}) :
    ∃ e, OneZeroEdge s t e ∧ isolates e = I ∧ endpoints e = {a,p} := by
  unfold configuration twoHeads onlyStar at h
  split_ifs at h with hs ht hm hn hw ht hw
  · have e := Forest.single.inj h
    have hn : widths t = 0 := by
      have hc := congrArg Multiset.card e.2.2
      rw [Multiset.card_cons,Multiset.card_singleton] at hc
      exact Multiset.card_eq_zero.mp (by omega)
    have hp : degree s = p := by
      have k := e.2.2
      rw [hn,Multiset.cons_zero,Multiset.singleton_inj] at k
      exact k
    refine ⟨_, .central hs ht hm hn,e.1,?_⟩
    rw [endpoints,hp,e.2.1]
    exact Multiset.cons_swap _ _ 0
  · have e := Forest.single.inj h
    have hc := congrArg Multiset.card e.2.2
    rw [Multiset.card_cons,Multiset.card_singleton] at hc
    exact (hm (Multiset.card_eq_zero.mp (by omega))).elim
  · obtain ⟨rfl,rfl,eq⟩ := Forest.single.inj h
    exact ⟨_,.left hs eq ht,rfl,rfl⟩
  · obtain ⟨rfl,rfl,eq⟩ := Forest.single.inj h
    exact ⟨_,.right ht eq hs,rfl,rfl⟩

lemma transport_edge (m : Trunk.Match s t u v) (h : OneZeroEdge s t e) :
    ∃ f, OneZeroEdge u v f ∧ isolates f = isolates e ∧ endpoints f = endpoints e := by
  obtain ⟨a,p,eq,ends⟩ := edge_config h
  have hm : nu s t ≠ 2 := by simp [nu,eq,matching]
  have hsame := m.nonpaired hm
  rw [eq] at hsame
  obtain ⟨b,q,k,he⟩ : ∃ b q : ℕ, configuration u v = .single (isolates e) b {q} ∧
      ({b,q} : Weights) = {a,p} := by
    generalize configuration u v = F at hsame ⊢
    cases F with
    | independent => contradiction
    | paired => contradiction
    | single J b N =>
      rcases hsame with ⟨hI,⟨rfl,rfl⟩|⟨h₁,h₂⟩⟩
      · exact ⟨a,p,by rw [hI],rfl⟩
      rw [Multiset.singleton_inj] at h₁
      subst b
      exact ⟨p,a,by rw [hI,h₂],Multiset.cons_swap _ _ 0⟩
  obtain ⟨f,hf,hi,hp⟩ := config_edge k
  exact ⟨f,hf,hi,hp.trans (he.trans ends.symm)⟩

/-- All hypotheses beyond the cut-table comparison concern only the
first tree. The possible exception is stated on both presentations. -/
theorem single_edge_recover (m : Trunk.Match s t u v) (h : OneZeroEdge s t e) :
    ∃ f, OneZeroEdge u v f ∧ isolates f = isolates e ∧ endpoints f = endpoints e ∧
      coreCut e = coreCut f ∧ (central e ↔ central f) ∧
      (¬central e → firstWeight e = firstWeight f ∨ (exceptional e ∧ exceptional f)) := by
  obtain ⟨f,hf,hi,hp⟩ := transport_edge m h
  have hr := congrArg Multiset.sum hi.symm
  exact ⟨f,hf,hi,hp,edge_recover m h hf hr,edge_orient m h hf hp.symm hr⟩

end D7.Zero
