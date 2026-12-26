import D7.SingleHeight

/-! # A genuine ambiguity would have two centres of width one -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero RowRec

variable {s t u v : Trunk.Side} {j : Kind}

lemma Free.last_child (e : Free s t u v) : ∃ k∈band t, ∀ i∈band t, i.1≤k.1 := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero e.present
  obtain ⟨k,hk,b⟩ := Finset.exists_max_image (band t).toFinset Prod.fst ⟨i,Multiset.mem_toFinset.mpr hi⟩
  exact ⟨k,Multiset.mem_toFinset.mp hk,fun z hz => b z (Multiset.mem_toFinset.mpr hz)⟩

lemma Free.excess (e : Free s t u v) (n : centreType t≠centreType v)
    (h : j∈band t) (b : ∀ i∈band t, i.1≤j.1) :
    (markedChange s t u v).natDegree=largest t v+j.1 := by
  have h₁ : 0<largest t v :=
    lt_of_lt_of_le (centre_positive e.trees.right) (le_max_left (degree t) (degree v))
  have h₂ := band_pos h
  have h₃ := mark_height n
  have h₄ := neighbour_top h b
  have x : markChange t v≠0 := by intro eq;rw [eq,natDegree_zero] at h₃;omega
  have y : neighbourPoly (band t)≠0 := by intro eq;rw [eq,natDegree_zero] at h₄;omega
  have f := e.near_degree (N:=max (largest t v) j.1) (fun k hk => (b k hk).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have ht := (natDegree_mul x y).trans (congrArg₂ (· + ·) h₃ h₄)
  rw [markedChange,natDegree_add_eq_right_of_natDegree_lt (by omega),ht]

lemma Free.thin (e : Free s t u v) (n : centreType t≠centreType v) :
    degree t=1 ∧ degree v=1 := by
  obtain ⟨k,hk,b⟩ := e.last_child
  have m := e.excess n hk b
  have r := e.room n
  have h := weights_height s r.le
  have h' := weights_height s (show (widths s).card≤degree s-1 by omega)
  have v₁ : 0<degree t := centre_positive e.trees.right
  have v₂ : 0<degree v := centre_positive e.trees.right'
  unfold largest at m
  have ne : markedChange s t u v≠0 := by intro f;rw [f,natDegree_zero] at m;omega
  have k₀ := e.far_degree b
  have ee := eq_neg_of_add_eq_zero_left e.polynomial
  have le := natDegree_mul_le (p:=weightsAt s (degree s)) (q:=farChange t v)
  rw [ee,natDegree_neg,natDegree_mul (weights_ne _ _) ne] at le
  omega

lemma thin_parts (d : degree t=1) (h : Alive t) (f : zeroRows t=0) :
    direct t=0 ∧ (band t).card=1 := by
  have b := band_card t
  rw [f,Multiset.card_zero] at b
  have pos := Multiset.card_pos.mpr h
  rw [degree_eq] at d
  exact ⟨Multiset.card_eq_zero.mp (by omega),by omega⟩

theorem Free.narrow (e : Free s t u v) (n : centreType t≠centreType v) :
    direct t=0 ∧ direct v=0 ∧ ∃ j, band t={j} := by
  obtain ⟨a,b⟩ := e.thin n
  obtain ⟨c,d⟩ := thin_parts a e.trees.right e.free
  exact ⟨c,(thin_parts b e.trees.right' e.symm.free).1,Multiset.card_eq_one.mp d⟩

end D7.Single
