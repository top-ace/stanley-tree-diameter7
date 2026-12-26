import D7.ZeroIncStrict

/-!
# Counting zero centres at matching number one

The edge case is decided by the peeled coefficient. With an isolated
zero there can be only one zero centre. For a larger star without
isolates the pole test decides whether the second centre is a leaf.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def BarePair (s t : Trunk.Side) := leaves s = 0 ∧ leaves t = 0

structure StarForm (s t : Trunk.Side) (d : ℕ) (M : Weights) : Prop where
  first : leaves s = 0
  sparse : widths t = 0
  centre : degree s = d
  spokes : spokeWeights s t = M

variable {s t u v : Trunk.Side} {d : ℕ} {M : Weights}

lemma pole_compare (m : Trunk.Match s t u v) (a : StarForm s t d M) (b : StarForm u v d M)
    (big : 2 ≤ M.card) : BarePair s t ↔ BarePair u v := by
  have eq := a.spokes.trans b.spokes.symm
  have lhs : 2 ≤ (spokeWeights s t).card := by rw [a.spokes]; exact big
  have rhs : 2 ≤ (spokeWeights u v).card := by rw [b.spokes]; exact big
  have h := congrArg start (pole_test_equal m a.sparse b.sparse lhs eq)
  have bound : benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) =
      benchmark (degree u) (spokeWeights u v) (sideMass u * sideMass v) := by
    rw [eq,a.centre,b.centre,mass_match m]
  constructor
  · rintro ⟨_,ht⟩
    refine ⟨b.first,?_⟩
    by_contra hv
    have k := two_centre_value a.first ht a.sparse m.right lhs
    rw [h,bound,one_centre_value b.first hv b.sparse rhs] at k
    exact (lt_irrefl _ k)
  rintro ⟨_,hv⟩
  refine ⟨a.first,?_⟩
  by_contra ht
  have k := two_centre_value b.first hv b.sparse m.right' rhs
  rw [← h,← bound,one_centre_value a.first ht a.sparse lhs] at k
  exact (lt_irrefl _ k)

lemma reverse_cuts (s t : Trunk.Side) :
    Cuts.cutTable (n:=2) s t = Cuts.cutTable (n:=2) t s := by
  rw [← Graph.all_subgraphs (n:=2) s t, ← Graph.all_subgraphs (n:=2) t s]
  let P := Graph.half (n:=2) s
  let Q := Graph.half (n:=2) t
  exact Graph.iso_invariant (Graph.flip P.graph Q.graph P.root Q.root true)

lemma exchange_left (m : Trunk.Match s t u v) : Trunk.Match t s u v :=
  ⟨m.right,m.left,m.left',m.right',(reverse_cuts t s).trans m.cuts⟩

lemma exchange_right (m : Trunk.Match s t u v) : Trunk.Match s t v u :=
  ⟨m.left,m.right,m.right',m.left',m.cuts.trans (reverse_cuts u v)⟩

lemma star_form (h : configuration s t = .single 0 d M) :
    StarForm s t d M ∨ StarForm t s d M := by
  unfold configuration twoHeads onlyStar at h
  split_ifs at h with hs ht hm hn hw ht hw
  · obtain ⟨_,e,k⟩ := Forest.single.inj h
    exact .inr ⟨ht,hm,e,by rw [spokeWeights,ite_eq_left hs,k]⟩
  · obtain ⟨_,e,k⟩ := Forest.single.inj h
    exact .inl ⟨hs,hn,e,by rw [spokeWeights,ite_eq_left ht,k]⟩
  · obtain ⟨w,e,k⟩ := Forest.single.inj h
    exact .inl ⟨hs,w,e,by rw [spokeWeights,ite_eq_right ht,k]⟩
  · obtain ⟨w,e,k⟩ := Forest.single.inj h
    exact .inr ⟨ht,w,e,by rw [spokeWeights,ite_eq_right hs,k]⟩

lemma bare_swap (s t : Trunk.Side) : BarePair s t ↔ BarePair t s := and_comm

lemma large_star_compare (m : Trunk.Match s t u v) (a : configuration s t = .single 0 d M)
    (b : configuration u v = .single 0 d M) (big : 2 ≤ M.card) :
    BarePair s t ↔ BarePair u v := by
  rcases star_form a with a|a <;> rcases star_form b with b|b
  · exact pole_compare m a b big
  · exact (pole_compare (exchange_right m) a b big).trans (bare_swap v u)
  · exact (bare_swap s t).trans (pole_compare (exchange_left m) a b big)
  exact (bare_swap s t).trans
    ((pole_compare (exchange_right (exchange_left m)) a b big).trans (bare_swap v u))

lemma no_bare_isolates {I : Weights} (hn : I ≠ 0) (h : configuration s t = .single I d M) :
    ¬ BarePair s t := by
  rintro ⟨hs,ht⟩
  rw [configuration,ite_eq_left hs,ite_eq_left ht,twoHeads] at h
  split_ifs at h
  · exact hn (Forest.single.inj h).1.symm
  · exact hn (Forest.single.inj h).1.symm

lemma location_flag {e : Placement} (h : OneZeroEdge s t e) : central e ↔ BarePair s t := by
  cases h with
  | central hs ht _ _ => simp [central,BarePair,hs,ht]
  | left _ _ ht => simp [central,BarePair,ht]
  | right _ _ ht => simp [central,BarePair,ht]

lemma star_edge_compare {I : Weights} {p : ℕ} (m : Trunk.Match s t u v)
    (h : configuration s t = .single I d {p}) : BarePair s t ↔ BarePair u v := by
  obtain ⟨e,he,_,_⟩ := config_edge h
  obtain ⟨f,hf,_,_,_,eq,_⟩ := single_edge_recover m he
  exact (location_flag he).symm.trans (eq.trans (location_flag hf))

theorem star_centre_count (m : Trunk.Match s t u v) (h : nu s t = 1) :
    BarePair s t ↔ BarePair u v := by
  obtain ⟨I,a,L,e⟩ : ∃ I a L, configuration s t = .single I a L := by
    unfold nu at h
    generalize configuration s t = F at h ⊢
    cases F <;> simp only [matching] at h <;> try contradiction
    exact ⟨_,_,_,rfl⟩
  have ha := configuration_regular m.left m.right
  rw [e] at ha
  have hn : L ≠ 0 := ha.2.nonempty
  have k := m.nonpaired (by omega)
  rw [e] at k
  by_cases hc : L.card = 1
  · obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp hc
    exact star_edge_compare m e
  have hl : L.card ≠ 0 := mt Multiset.card_eq_zero.mp hn
  obtain ⟨J,b,N,f⟩ : ∃ J b N, configuration u v = .single J b N := by
    generalize configuration u v = G at k ⊢
    cases G <;> try contradiction
    exact ⟨_,_,_,rfl⟩
  rw [f] at k
  rcases k with ⟨rfl,⟨rfl,rfl⟩|⟨eq,_⟩⟩
  · by_cases hi : I=0
    · subst I
      exact large_star_compare m e f (by omega)
    exact iff_of_false (no_bare_isolates hi e) (no_bare_isolates hi f)
  exact (hc (Multiset.card_eq_one.mpr ⟨_,eq⟩)).elim

end D7.Zero
