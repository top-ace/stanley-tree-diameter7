import D7.CentralEdge
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Rooted presentations and the independence of child order
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Geometry
open Graph Edges

def Same (P Q : Pointed) : Prop :=
  ∃ e : P.graph ≃g Q.graph, e P.root=Q.root

lemma same_refl (P : Pointed) : Same P P := ⟨RelIso.refl _,rfl⟩

lemma same_trans {P Q R : Pointed} (a : Same P Q) (b : Same Q R) : Same P R := by
  obtain ⟨e,h⟩ := a
  obtain ⟨f,k⟩ := b
  exact ⟨e.trans f,by rw [RelIso.trans_apply,h,k]⟩

def joinIso {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    (attach P Q).graph ≃g (attach R S).graph where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact f.map_adj_iff
    · change (true=true ∧ f x=R.root ∧ g y=S.root) ↔ (true=true ∧ x=P.root ∧ y=Q.root)
      rw [←a,←b,f.injective.eq_iff,g.injective.eq_iff]
    · change (true=true ∧ f y=R.root ∧ g x=S.root) ↔ (true=true ∧ y=P.root ∧ x=Q.root)
      rw [←a,←b,f.injective.eq_iff,g.injective.eq_iff]
    · exact g.map_adj_iff

lemma join_left {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    joinIso f g a b (inl P.root)=inl R.root := congrArg inl a

lemma join_right {P Q R S : Pointed} (f : P.graph ≃g R.graph) (g : Q.graph ≃g S.graph)
    (a : f P.root=R.root) (b : g Q.root=S.root) :
    joinIso f g a b (inr Q.root)=inr S.root := congrArg inr b

lemma same_attach {P Q R S : Pointed} (a : Same P R) (b : Same Q S) :
    Same (attach P Q) (attach R S) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨joinIso f g h k,join_left f g h k⟩

def swapEquiv (A B C : Type) : ((A ⊕ B) ⊕ C) ≃ ((A ⊕ C) ⊕ B) :=
  (Equiv.sumAssoc A B C).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm B C)).trans (Equiv.sumAssoc A C B).symm)

def swapIso (P Q R : Pointed) :
    (attach (attach P Q) R).graph ≃g (attach (attach P R) Q).graph where
  toEquiv := swapEquiv P.V Q.V R.V
  map_rel_iff' := by
    rintro ((x|x)|x) ((y|y)|y)
    · rfl
    · change (true=true ∧ inl x = (inl P.root : P.V ⊕ R.V) ∧ y=Q.root) ↔
        (true=true ∧ x=P.root ∧ y=Q.root)
      simp
    · change (true=true ∧ x=P.root ∧ y=R.root) ↔
        (true=true ∧ inl x = (inl P.root : P.V ⊕ Q.V) ∧ y=R.root)
      simp
    · change (true=true ∧ inl y = (inl P.root : P.V ⊕ R.V) ∧ x=Q.root) ↔
        (true=true ∧ y=P.root ∧ x=Q.root)
      simp
    · rfl
    · change (true=true ∧ inr y = (inl P.root : P.V ⊕ R.V) ∧ x=Q.root) ↔
        (true=true ∧ inr x = (inl P.root : P.V ⊕ Q.V) ∧ y=R.root)
      simp
    · change (true=true ∧ y=P.root ∧ x=R.root) ↔
        (true=true ∧ inl y = (inl P.root : P.V ⊕ Q.V) ∧ x=R.root)
      simp
    · change (true=true ∧ inr x = (inl P.root : P.V ⊕ R.V) ∧ y=Q.root) ↔
        (true=true ∧ inr y = (inl P.root : P.V ⊕ Q.V) ∧ x=R.root)
      simp
    · rfl

theorem build_perm {I : Type} (f : I → Pointed) {xs ys : List I} (h : xs.Perm ys) :
    Same (build f xs) (build f ys) := by
  induction h with
  | nil => exact same_refl _
  | cons x _ ih => exact same_attach ih (same_refl (f x))
  | swap x y t => exact ⟨swapIso (build f t) (f x) (f y),rfl⟩
  | trans _ _ a b => exact same_trans a b

lemma add_child {k : ℕ} (s : Multiset (Shape k)) (v : Shape k) :
    Same (attach (half s) (realize k v)) (half (v ::ₘ s)) := by
  have h : List.Perm (v :: s.toList) (v ::ₘ s).toList := by
    rw [←Multiset.coe_eq_coe]
    rw [Multiset.coe_toList]
    change v ::ₘ (s.toList : Multiset (Shape k)) = v ::ₘ s
    rw [Multiset.coe_toList]
  exact build_perm (realize k) h

end D7.Geometry
