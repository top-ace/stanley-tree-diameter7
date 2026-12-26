import D7.Regions

/-!
# The full component-size invariant of a finite simple graph

The sum ranges over all spanning subgraphs, with one singleton multiset
per spanning subgraph. The resulting multiplicities are ordinary unsigned
power-sum coefficients of a tree. No marked root occurs in this definition.
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Graph
open D7.Cuts D7.Edges

abbrev Data := Multiset Part

/-- Use one enumeration regardless of decidable equality on the ambient vertices. -/
noncomputable instance (priority := high) spanFintype {A : Type} [Fintype A]
    (G : SimpleGraph A) : Fintype (Span G) := Fintype.ofFinite _

def invariant {A : Type} [Fintype A] (G : SimpleGraph A) : Data :=
  ∑ i : Span G, {profile i.1}

def response {D : Type} [AddCommMonoid D] {A : Type} [Fintype A] (G : SimpleGraph A) (a : A) (f : Record → D) : D :=
  ∑ i : Span G, f (record i.1 a)

lemma unmark {A : Type} [Fintype A] (G : SimpleGraph A) (a : A) :
    invariant G = response G a (fun r => {close r}) := by
  simp only [invariant,response,close_record]

lemma joined_sum {D : Type} [AddCommMonoid D] {A B : Type} [Fintype A] [Fintype B]
    (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (f : Record → D) :
    response (glue G H a b true) (inl a) f =
    response G a (fun u => response H b (fun v => f (join u v) + f (dropEdge u v))) := by
  unfold response
  rw [← Equiv.sum_comp (edgeEquiv G H a b) (fun i => f (record i.1 (inl a)))]
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun j => ?_)
  rw [Fintype.sum_bool]
  change f (record (glue i.1 j.1 a b true) (inl a)) +
    f (record (glue i.1 j.1 a b false) (inl a)) = _
  rw [keep_record,drop_record]

/-- Pointing is used by the construction only. -/
structure Pointed where
  V : Type
  [vertices : Fintype V]
  graph : SimpleGraph V
  root : V

attribute [instance] Pointed.vertices

def one : Pointed where
  V := Unit
  graph := ⊥
  root := ()

def attach (S T : Pointed) : Pointed where
  V := S.V ⊕ T.V
  graph := glue S.graph T.graph S.root T.root true
  root := inl S.root

def Fits (S : Pointed) (t : Table) : Prop :=
  ∀ {D : Type} [AddCommMonoid D], ∀ f : Record → D, response S.graph S.root f = (t.map f).sum

lemma fits_one : Fits one leaf := by
  let e : Span (⊥ : SimpleGraph Unit) := ⟨⊥,le_rfl⟩
  have er : record e.1 () = ⟨0,0⟩ := by
    have hr : region e.1 () = {()} := by
      ext x
      cases x
      simp [Reachable.rfl]
    have he : rest e.1 () = ∅ := by
      ext s
      simp [mem_rest,Reachable.rfl]
    simp [record,hr,he,sizes]
  intro D inst f
  change (∑ i : Span (⊥ : SimpleGraph Unit), f (record i.1 ())) = _
  rw [Fintype.sum_eq_single e]
  · simp [er,leaf]
  · intro i hi
    exact (hi (Subtype.ext (le_bot_iff.mp i.2))).elim

lemma sum_flat {D : Type} [AddCommMonoid D] {α : Type} (l : List α) (f : Record → D) (g : α → Table) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

lemma fits_attach {S T : Pointed} {s t : Table} (hs : Fits S s) (ht : Fits T t) :
    Fits (attach S T) (graft s t) := by
  intro D inst f
  change response (glue S.graph T.graph S.root T.root true) (inl S.root) f = _
  unfold Fits at ht hs
  rw [joined_sum,hs]
  simp only [ht, graft,sum_flat,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

lemma fits_data {S : Pointed} {s : Table} (h : Fits S s) :
    invariant S.graph = data s := by
  unfold Fits at h
  rw [unmark _ S.root,h]
  unfold data
  clear h
  induction s with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,Multiset.singleton_add]
    rfl

def build {α : Type} (f : α → Pointed) : List α → Pointed
  | [] => one
  | a :: l => attach (build f l) (f a)

def realize : (n : ℕ) → Shape n → Pointed
  | 0, _ => one
  | n+1, s => build (realize n) (Multiset.toList s)

def half {n : ℕ} (s : Multiset (Shape n)) := build (realize n) s.toList
def whole {n : ℕ} (s t : Multiset (Shape n)) := attach (half s) (half t)

theorem fits_build (n : ℕ) (h : ∀ s : Shape n, Fits (realize n s) (rooted n s))
    (l : List (Shape n)) : Fits (build (realize n) l) (sprout (rooted n) l) := by
  induction l with
  | nil => exact fits_one
  | cons a l ih => exact fits_attach ih (h a)

theorem fits_realize (n : ℕ) (s : Shape n) : Fits (realize n s) (rooted n s) := by
  induction n with
  | zero => exact fits_one
  | succ n ih => exact fits_build n ih (Multiset.toList s)

theorem fits_half {n : ℕ} (s : Multiset (Shape n)) : Fits (half s) (centre s) :=
  fits_build n (fits_realize n) s.toList

/-- Exact equality as multisets of multisets of natural numbers. -/
theorem all_subgraphs {n : ℕ} (s t : Multiset (Shape n)) :
    invariant (whole s t).graph = cutTable s t :=
  fits_data (fits_attach (fits_half s) (fits_half t))

theorem recover_sides {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s+t=u+v)
    (h : invariant (whole s t).graph = invariant (whole u v).graph) :
    s=u ∧ t=v ∨ s=v ∧ t=u :=
  allocate s t u v pool (by rwa [←all_subgraphs,←all_subgraphs])

theorem recover_graph {n : ℕ} (s t u v : Multiset (Shape n))
    (pool : s+t=u+v)
    (h : invariant (whole s t).graph = invariant (whole u v).graph) :
    Nonempty ((whole s t).graph ≃g (whole u v).graph) := by
  rcases recover_sides s t u v pool h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨RelIso.refl _⟩
  · exact ⟨flip (half s).graph (half t).graph (half s).root (half t).root true⟩

end D7.Graph
