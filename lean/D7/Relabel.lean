import D7.GraphData

/-! # Relabelling invariance and passage to arbitrary vertex types -/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Graph
open D7.Edges

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H)

def transport (S : Span G) : Span H :=
  ⟨S.1.comap e.symm, fun {_ _} h => e.symm.map_adj_iff.mp (S.2 h)⟩

lemma undo (S : Span G) : transport e.symm (transport e S) = S := by
  apply Subtype.ext
  apply SimpleGraph.ext
  funext u v
  change S.1.Adj (e.symm (e u)) (e.symm (e v)) = S.1.Adj u v
  rw [e.symm_apply_apply,e.symm_apply_apply]

def spanIso : Span G ≃ Span H where
  toFun := transport e
  invFun := transport e.symm
  left_inv := undo e
  right_inv := undo e.symm

def restricted (S : Span G) : S.1 ≃g (transport e S).1 where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change S.1.Adj (e.symm (e u)) (e.symm (e v)) ↔ S.1.Adj u v
    rw [e.symm_apply_apply,e.symm_apply_apply]

variable [Fintype A] [Fintype B]

lemma iso_region (x : A) : (region G x).map e.toEquiv.toEmbedding = region H (e x) := by
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [Finset.mem_map_equiv,mem_region,mem_region]
  change G.Reachable x (e.symm (e z)) ↔ _
  rw [e.symm_apply_apply,SimpleGraph.Iso.reachable_iff]

def liftBlocks : Finset A ↪ Finset B :=
  ⟨Finset.map e.toEquiv.toEmbedding,Finset.map_injective _⟩

lemma iso_blocks : (blocks G).map (liftBlocks e) = blocks H := by
  ext s
  rw [Finset.mem_map,mem_blocks]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨x,rfl⟩ := (mem_blocks G).mp ht
    exact ⟨e x,(iso_region e x).symm⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨_,(mem_blocks G).mpr ⟨x,rfl⟩,iso_region e x⟩

include e in
theorem iso_profile : profile G = profile H := by
  unfold profile sizes
  rw [← iso_blocks e,Finset.map_val,Multiset.map_map]
  have eh : Finset.card ∘ (liftBlocks e) = Finset.card := by
    funext s
    exact Finset.card_map _
  rw [eh]

include e in
theorem iso_invariant : invariant G = invariant H := by
  unfold invariant
  apply Fintype.sum_equiv (spanIso e)
  intro S
  exact congrArg (fun p => ({p} : Data)) (iso_profile (restricted e S))

/-- Presentation by two families of rooted branches on a distinguished edge. -/
def Presents {A : Type} (G : SimpleGraph A) {n : ℕ} (s t : Multiset (Shape n)) :=
  Nonempty (G ≃g (whole s t).graph)

theorem transport_recovery {n : ℕ} {s t u v : Multiset (Shape n)}
    (g : Presents G s t) (h : Presents H u v) (pool : s+t=u+v)
    (inv : invariant G = invariant H) :
    (s=u ∧ t=v ∨ s=v ∧ t=u) ∧ Nonempty (G ≃g H) := by
  obtain ⟨p⟩ := g
  obtain ⟨q⟩ := h
  rw [iso_invariant p,iso_invariant q] at inv
  obtain ⟨r⟩ := recover_graph s t u v pool inv
  exact ⟨recover_sides s t u v pool inv,⟨(p.trans r).trans q.symm⟩⟩

end D7.Graph
