import D7.JoinMetric

/-!
# Cutting an actual finite tree at an edge

The two parts are the induced graphs on a component after deleting
the edge and on its complement. Joining them gives the original graph
with both endpoints specified.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {A : Type} {G : SimpleGraph A} {a b : A}

def near (G : SimpleGraph A) (a b : A) := (G.deleteEdges {s(a,b)}).Reachable a

lemma far (ht : G.IsTree) (hab : G.Adj a b) : ¬near G a b b :=
  isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hab)

lemma only_edge (ht : G.IsTree) (hab : G.Adj a b)
    {x y : A} (hx : near G a b x) (hy : ¬near G a b y) :
    G.Adj x y ↔ x=a ∧ y=b := by
  constructor
  · intro h
    have e : s(x,y)=s(a,b) := by
      by_contra ne
      exact hy (hx.trans (deleteEdges_adj.mpr ⟨h,ne⟩).reachable)
    rcases Sym2.eq_iff.mp e with h₁ | h₂
    · exact h₁
    · exact (far ht hab (h₂.1 ▸ hx)).elim
  · rintro ⟨rfl,rfl⟩
    exact hab

def recombine (ht : G.IsTree) (hab : G.Adj a b) :
    glue (G.induce {x | near G a b x}) (G.induce {x | ¬near G a b x})
      ⟨a,Reachable.rfl⟩ ⟨b,far ht hab⟩ true ≃g G where
  toEquiv := Equiv.sumCompl (near G a b)
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact induce_adj.symm
    · change G.Adj x.val y.val ↔ true=true ∧ x=⟨a,_⟩ ∧ y=⟨b,_⟩
      rw [only_edge ht hab x.property y.property,eq_self_iff_true,true_and,Subtype.ext_iff,Subtype.ext_iff]
    · change G.Adj x.val y.val ↔ true=true ∧ y=⟨a,_⟩ ∧ x=⟨b,_⟩
      rw [adj_comm,only_edge ht hab y.property x.property,eq_self_iff_true,true_and,
        Subtype.ext_iff,Subtype.ext_iff]
    · exact induce_adj.symm

variable [Fintype A]

theorem bisect (ht : G.IsTree) (hab : G.Adj a b) :
    ∃ (P Q : Pointed) (e : (attach P Q).graph ≃g G),
      e (inl P.root)=a ∧ e (inr Q.root)=b ∧ P.graph.IsTree ∧ Q.graph.IsTree ∧
      Fintype.card P.V + Fintype.card Q.V = Fintype.card A := by
  let L : Set A := {x | near G a b x}
  let R : Set A := {x | ¬near G a b x}
  let P : Pointed := ⟨L,G.induce L,⟨a,Reachable.rfl⟩⟩
  let Q : Pointed := ⟨R,G.induce R,⟨b,far ht hab⟩⟩
  let e : (attach P Q).graph ≃g G := recombine ht hab
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected :=
    e.connected_iff.mpr ht.connected
  refine ⟨P,Q,e,rfl,rfl,⟨left_connected hc,ht.isAcyclic.induce L⟩,
    ⟨right_connected hc,ht.isAcyclic.induce R⟩,?_⟩
  rw [←Fintype.card_sum]
  exact Fintype.card_congr e.toEquiv

end D7.Geometry
