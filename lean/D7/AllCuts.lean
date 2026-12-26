import D7.CanonicalPool

/-!
# From equality of ordinary chromatic symmetric functions to all cuts

The bound on the root distances can be taken from the finite vertex
set. No diameter or distinguished-edge condition is needed here.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Distance
open Graph Geometry Colours Palette Edges

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}

lemma realize_probe {ι : Type} [Fintype ι] (w : ι → ℚ) (n : ℕ) (r : Shape n) :
    csf (realize n r).graph w = probe w (Power.ordinary (realize n r).graph) := by
  rw [←Power.unsigned_read,fits_data (fits_realize n r),probe_table]
  exact forget w (agree_realize w n r)

lemma tree_probe (ht : G.IsTree) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    csf G w = probe w (Power.ordinary G) := by
  obtain ⟨x⟩ := ht.connected.nonempty
  let P : Pointed := ⟨A,G,x⟩
  let k := Finset.univ.sup (G.dist x)
  have hh : Height P k := fun v => Finset.le_sup (f:=G.dist x) (Finset.mem_univ v)
  obtain ⟨r,e,_⟩ := Geometry.encode k P ht hh
  change G ≃g (realize k r).graph at e
  rw [csf_iso e,←Power.unsigned_read,iso_invariant e,Power.unsigned_read,realize_probe]

theorem cuts_iff (ht : G.IsTree) (ht' : H.IsTree) :
    EqualChromatic G H ↔ invariant G = invariant H := by
  rw [palette_iff]
  constructor
  · intro h
    apply Power.no_loss
    rw [Power.unsigned_read,Power.unsigned_read]
    apply separates
    intro ι _ w
    rw [←tree_probe ht,←tree_probe ht']
    exact h ι w
  intro h ι _ w
  rw [tree_probe ht,tree_probe ht',←Power.unsigned_read,←Power.unsigned_read,h]

end D7.Distance
