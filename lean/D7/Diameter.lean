import D7.JoinCounts

/-!
# Recovering the diameter and removing the second diameter hypothesis

The sum of squared component sizes counts ordered pairs in common
components. Its weighted average is exactly the distance polynomial
of the tree. This includes the diagonal entries at distance zero.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum Polynomial
namespace D7.Distance
open Graph Geometry

theorem count_induction (n : ℕ) :
    ∀ P : Pointed, Fintype.card P.V ≤ n → P.graph.IsTree → Correct P.graph P.root := by
  induction n with
  | zero =>
    intro P h _
    have hp := Fintype.card_pos_iff.mpr (show Nonempty P.V from ⟨P.root⟩)
    omega
  | succ n ih =>
    intro P h ht
    by_cases alone : ∀ x, x=P.root
    · exact (move (singleIso P alone) _).mpr correct_one
    push Not at alone
    obtain ⟨x,hx⟩ := alone
    obtain ⟨b,hb,_⟩ := next_on ht.connected P.root x (ht.connected.pos_dist_of_ne hx.symm)
    obtain ⟨L,R,e,he,_,hl,hr,hc⟩ := bisect ht hb
    have hp := Fintype.card_pos_iff.mpr (show Nonempty L.V from ⟨L.root⟩)
    have hq := Fintype.card_pos_iff.mpr (show Nonempty R.V from ⟨R.root⟩)
    have lc := ih L (by omega) hl
    have rc := ih R (by omega) hr
    let f : glue L.graph R.graph L.root R.root true ≃g P.graph := e
    have hh := attached (f.connected_iff.mpr ht.connected) lc rc
    have t := (move f (inl L.root)).mp hh
    change f (inl L.root)=P.root at he
    rwa [he] at t

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

theorem from_cuts (ht : G.IsTree) : ordered G = linear tally (invariant G) := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let P : Pointed := ⟨A,G,x⟩
  have hh : Correct G x := count_induction (Fintype.card A) P le_rfl ht
  exact hh.2.2.symm.trans (pair_read G x)

theorem distance_distribution (ht : G.IsTree) (ht' : H.IsTree) (he : EqualChromatic G H) :
    ordered G=ordered H := by
  rw [from_cuts ht,from_cuts ht',(cuts_iff ht ht').mp he]

lemma diameter_term (ht : G.IsTree) : 0 < (ordered G).coeff G.diam := by
  have : Nonempty A := ht.connected.nonempty
  obtain ⟨u,v,h⟩ := exists_dist_eq_diam (G:=G)
  simp only [ordered,fromRoot,finsetSum_coeff,coeff_X_pow]
  apply Finset.sum_pos'
  · intro x _
    apply Finset.sum_nonneg
    intro y _
    split <;> simp
  refine ⟨u,Finset.mem_univ _,Finset.sum_pos' ?_ ?_⟩
  · intro x _
    split <;> simp
  exact ⟨v,Finset.mem_univ _,by simp [h]⟩

lemma beyond (ht : G.IsTree) {k : ℕ} (hk : G.diam<k) : (ordered G).coeff k=0 := by
  have : Nonempty A := ht.connected.nonempty
  have hd := connected_iff_ediam_ne_top.mp ht.connected
  simp only [ordered,fromRoot,finsetSum_coeff,coeff_X_pow]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  exact ite_eq_right (lt_of_le_of_lt (dist_le_diam hd) hk).ne'

theorem diameter (ht : G.IsTree) (ht' : H.IsTree) (he : EqualChromatic G H) :
    G.diam=H.diam := by
  have e := distance_distribution ht ht' he
  rcases lt_trichotomy G.diam H.diam with h|h|h
  · have t := beyond ht h
    rw [e] at t
    exact False.elim ((diameter_term ht').ne' t)
  · exact h
  have t := beyond ht' h
  rw [←e] at t
  exact False.elim ((diameter_term ht).ne' t)

/-- Only the first tree carries a diameter assumption. -/
theorem odd_reduction {n : ℕ} (ht : G.IsTree) (ht' : H.IsTree)
    (hd : G.diam=2*n+3) (he : EqualChromatic G H) :
    Nonempty (G ≃g H) ↔ pool G n = pool H n :=
  reduction ht ht' hd ((diameter ht ht' he).symm.trans hd) he

theorem diameter_seven_reduction (ht : G.IsTree) (ht' : H.IsTree)
    (hd : G.diam=7) (he : EqualChromatic G H) :
    H.diam=7 ∧ G.radius=4 ∧ H.radius=4 ∧
    (Nonempty (G ≃g H) ↔ pool G 2 = pool H 2) := by
  have hh := (diameter ht ht' he).symm.trans hd
  exact ⟨hh,(Geometry.diameter_seven ht hd).1,(Geometry.diameter_seven ht' hh).1,
    odd_reduction ht ht' hd he⟩

end D7.Distance
