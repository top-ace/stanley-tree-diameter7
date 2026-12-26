import D7.Allocation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A bridge between two finite simple graphs

The spanning subgraphs of the joined graph are in bijection with
two spanning subgraphs and one bit for the bridge. The reachability
formulas hold without any acyclicity hypothesis on the halves.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph

variable {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
  (a : A) (b : B) (k : Bool)

/-- Keep the edge from a to b precisely when the bit is set. -/
def glue : SimpleGraph (A ⊕ B) where
  Adj
    | inl x, inl y => G.Adj x y
    | inr x, inr y => H.Adj x y
    | inl x, inr y => k = true ∧ x=a ∧ y=b
    | inr y, inl x => k = true ∧ x=a ∧ y=b
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact H.symm.symm _ _ h
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl x
    · exact H.loopless.irrefl x

abbrev Span {A : Type} (W : SimpleGraph A) := {S : SimpleGraph A // S ≤ W}

def assemble (i : Span G) (j : Span H) (edge : Bool) : Span (glue G H a b true) :=
  ⟨glue i.1 j.1 a b edge, by
    rintro (x|x) (y|y) h
    · exact i.2 h
    · exact ⟨rfl,h.2⟩
    · exact ⟨rfl,h.2⟩
    · exact j.2 h⟩

def restrictL (F : Span (glue G H a b true)) : Span G :=
  ⟨F.1.comap inl, fun {_ _} h => F.2 h⟩

def restrictR (F : Span (glue G H a b true)) : Span H :=
  ⟨F.1.comap inr, fun {_ _} h => F.2 h⟩

def bridgeBit (F : Span (glue G H a b true)) : Bool :=
  decide (F.1.Adj (inl a) (inr b))

lemma crossing (F : Span (glue G H a b true)) (x : A) (y : B) :
    F.1.Adj (inl x) (inr y) ↔ bridgeBit G H a b F = true ∧ x=a ∧ y=b := by
  rw [bridgeBit,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨_,rfl,rfl⟩ := F.2 h
    exact ⟨h,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl⟩
    exact h

def edgeEquiv : (Span G × Span H × Bool) ≃ Span (glue G H a b true) where
  toFun p := assemble G H a b p.1 p.2.1 p.2.2
  invFun F := (restrictL G H a b F, restrictR G H a b F, bridgeBit G H a b F)
  left_inv := by
    rintro ⟨i,j,e⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext
      exact SimpleGraph.ext rfl
    · apply Subtype.ext
      exact SimpleGraph.ext rfl
    · cases e <;> simp [bridgeBit,assemble,glue]
  right_inv := by
    intro F
    apply Subtype.ext
    apply SimpleGraph.ext
    funext x y
    apply propext
    cases x <;> cases y
    · rfl
    · exact (crossing G H a b F _ _).symm
    · exact (crossing G H a b F _ _).symm.trans (F.1.adj_comm _ _)
    · rfl

def flip : glue G H a b k ≃g glue H G b a k where
  toEquiv := Equiv.sumComm A B
  map_rel_iff' := by
    rintro (x|x) (y|y) <;> simp [glue,and_comm]

lemma travel {V W : Type} {S : SimpleGraph V} {T : SimpleGraph W}
    (f : V → W) (hf : ∀ ⦃u v⦄, S.Adj u v → T.Reachable (f u) (f v))
    {u v} (p : S.Reachable u v) : T.Reachable (f u) (f v) := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact Reachable.rfl
  | tail _ e ih => exact ih.trans (hf e)

lemma left_project {u v : A ⊕ B} (h : (glue G H a b k).Reachable u v) :
    G.Reachable (u.elim id (fun _ => a)) (v.elim id (fun _ => a)) := by
  refine travel (fun x => x.elim id (fun _ => a)) ?_ h
  rintro (x|x) (y|y) adj
  · exact Adj.reachable (G:=G) adj
  · obtain ⟨_,rfl,_⟩ := adj
    exact Reachable.rfl
  · obtain ⟨_,rfl,_⟩ := adj
    exact Reachable.rfl
  · exact Reachable.rfl

lemma right_project {u v : A ⊕ B} (h : (glue G H a b k).Reachable u v) :
    H.Reachable (u.elim (fun _ => b) id) (v.elim (fun _ => b) id) := by
  refine travel (fun x => x.elim (fun _ => b) id) ?_ h
  rintro (x|x) (y|y) adj
  · exact Reachable.rfl
  · obtain ⟨_,_,rfl⟩ := adj
    exact Reachable.rfl
  · obtain ⟨_,_,rfl⟩ := adj
    exact Reachable.rfl
  · exact Adj.reachable (G:=H) adj

lemma left_iff (x y : A) :
    (glue G H a b k).Reachable (inl x) (inl y) ↔ G.Reachable x y :=
  ⟨fun h => left_project G H a b k h, fun h => travel inl (fun {_ _} e => Adj.reachable e) h⟩

lemma right_iff (x y : B) :
    (glue G H a b k).Reachable (inr x) (inr y) ↔ H.Reachable x y :=
  ⟨fun h => right_project G H a b k h, fun h => travel inr (fun {_ _} e => Adj.reachable e) h⟩

lemma same_bank {u v : A ⊕ B} (h : (glue G H a b false).Reachable u v) :
    u.isLeft = v.isLeft := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail x y _ e ih =>
    apply ih.trans
    cases x <;> cases y <;> simp_all [glue]

lemma across_iff (x : A) (y : B) :
    (glue G H a b k).Reachable (inl x) (inr y) ↔
      k=true ∧ G.Reachable x a ∧ H.Reachable b y := by
  constructor
  · intro h
    refine ⟨?_,left_project G H a b k h,right_project G H a b k h⟩
    cases k
    · have h' := same_bank G H a b h
      contradiction
    · rfl
  · rintro ⟨rfl,hx,hy⟩
    have e : (glue G H a b true).Adj (inl a) (inr b) := ⟨rfl,rfl,rfl⟩
    exact ((left_iff G H a b true x a).mpr hx).trans
      (e.reachable.trans ((right_iff G H a b true b y).mpr hy))

end D7.Graph
