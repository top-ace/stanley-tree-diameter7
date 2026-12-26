import D7.StateDual

/-!
# The unordered endpoint degrees follow from the cut table

The two entries of the infinitesimal palette track the one-edge
correction at each attachment. The normalized linear coefficient
is the sum of products of the endpoint chances.
-/

noncomputable section
namespace D7.State
open D7.Edges D7.Cuts

variable (x y : ℚ) {n : ℕ}

lemma input_empty :
    carries x y leaf 0 0 0 := by
  refine ⟨1,one_pos,?_,?_⟩ <;> simp [twoInput,entry_leaf,flow_one]

lemma input_cons (b : Shape n) (s : Multiset (Shape n)) (i : Fin 2) :
    twoInput x y (centre (b ::ₘ s)) i =
      twoOutput x y (rooted n b) i * twoInput x y (centre s) i := by
  rw [twoInput,entry_centre,Multiset.map_cons,Multiset.prod_cons,twoInput,entry_centre]
  rfl

lemma input_centre (h : ∀ b : Shape n, transmits x y (rooted n b) (arity n b)
    (edgeSum x y (under n b))) (s : Multiset (Shape n)) :
    carries x y (centre s) s.card (childSum x y s) (childChance x y s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [centre,Multiset.toList_zero,sprout,Multiset.card_zero,childSum,
      childChance,Multiset.map_zero,Multiset.sum_zero]
    exact input_empty _ _
  | cons b s ih =>
    obtain ⟨u,hu,h₀,h₁⟩ := h b
    obtain ⟨v,hv,e₀,e₁⟩ := ih
    refine ⟨u*v,mul_pos hu hv,?_,?_⟩
    · rw [input_cons,h₀,e₀,flow_mul]
      simp only [childSum,Multiset.map_cons,Multiset.sum_cons]
    rw [input_cons,h₁,e₁,flow_mul,Multiset.card_cons,pow_succ]
    simp only [childSum,childChance,Multiset.map_cons,Multiset.sum_cons]
    congr 1 <;> ring

lemma output_rooted (hx : 0 < x) (hy : 0 < y) (n : ℕ) (b : Shape n) :
    transmits x y (rooted n b) (arity n b) (edgeSum x y (under n b)) := by
  induction n with
  | zero =>
    simpa [rooted,arity,under,edgeSum] using propagate x y hx hy (input_empty x y)
  | succ n ih =>
    change Multiset (Shape n) at b
    change transmits x y (centre b) b.card (edgeSum x y (within b))
    rw [within_sum]
    exact propagate x y hx hy (input_centre x y ih b)

theorem degree_linear (hx : 0 < x) (hy : 0 < y) (s t : Multiset (Shape n)) :
    ∃ u : ℚ, 0 < u ∧ evaluate (twoVertex x y) (twoExtra x y) (cutTable s t) =
      flow u (edgeSum x y (degreePairs s t)) := by
  have ih := output_rooted x y hx hy n
  have h := closing x y hx hy (input_centre x y ih s)
    (propagate x y hx hy (input_centre x y ih t))
  rw [cutTable,degreePairs,edgeSum_cons,edgeSum_add,within_sum,within_sum,
    add_comm (chance x y s.card * chance x y t.card)]
  exact h

theorem degree_pairs_eq {s t u v : Multiset (Shape n)} (h : cutTable s t = cutTable u v) :
    degreePairs s t = degreePairs u v := by
  apply edgeSum_injective (pairs_ordered _ _) (pairs_ordered _ _)
  intro a b ha hb
  obtain ⟨k,hk,e⟩ := degree_linear a b ha hb s t
  obtain ⟨l,_,f⟩ := degree_linear a b ha hb u v
  rw [h,f] at e
  exact flow_inj hk e.symm

end D7.State

