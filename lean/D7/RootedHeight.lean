import D7.Bisect

/-!
# Any finite rooted tree with a distance bound has a shape

The height of the tree detached at a neighbour decreases by one.
The part containing the root still has the old height bound and
strictly fewer vertices. These are the two induction parameters.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph Edges

lemma next_on {A : Type} {G : SimpleGraph A} (ht : G.Connected) (x y : A)
    (h : 0<G.dist x y) : ∃ z, G.Adj x z ∧ G.dist x y=G.dist z y + 1 := by
  obtain ⟨p,hp⟩ := ht.exists_walk_length_eq_dist x y
  cases p with
  | nil => simp at h
  | @cons x z y e p =>
    have lo := dist_le p
    have hi := ht.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [dist_eq_one_iff_adj.mpr e] at hi
    rw [Walk.length_cons] at hp
    exact ⟨z,e,by omega⟩

def Height (P : Pointed) (k : ℕ) := ∀ v, P.graph.dist P.root v ≤ k

def singleIso (P : Pointed) (h : ∀ v, v=P.root) : P.graph ≃g one.graph where
  toFun := fun _ => ()
  invFun := fun _ => P.root
  left_inv := fun x => (h x).symm
  right_inv := fun _ => rfl
  map_rel_iff' := by
    intro x y
    rw [h x,h y]
    exact iff_of_false one.graph.irrefl P.graph.irrefl

lemma single (P : Pointed) (h : ∀ v, v=P.root) : Same P one :=
  ⟨singleIso P h,rfl⟩

lemma source_height {S P Q : Pointed} {k : ℕ}
    (e : (attach P Q).graph ≃g S.graph) (a : e (inl P.root) = S.root)
    (ht : S.graph.IsTree) (hh : Height S (k+1)) : Height P (k+1) ∧ Height Q k := by
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected :=
    e.connected_iff.mpr ht.connected
  constructor
  · intro v
    have h := hh (e (inl v))
    rw [←a] at h
    have h' := (e.dist_eq (inl P.root) (inl v)).ge.trans h
    exact (left_dist hc P.root v).ge.trans h'
  intro v
  have h := hh (e (inr v))
  rw [←a] at h
  have h' := (e.dist_eq (inl P.root) (inr v)).ge.trans h
  have hg : (attach P Q).graph.dist (inl P.root) (inr v) =
      P.graph.dist P.root P.root+1+Q.graph.dist Q.root v := cross_dist hc P.root v
  rw [hg,dist_self] at h'
  omega

lemma root_decomposition (k : ℕ)
    (ih : ∀ P : Pointed, P.graph.IsTree → Height P k →
          ∃ v : Shape k, Same P (realize k v)) (n : ℕ) :
    ∀ S : Pointed, Fintype.card S.V ≤ n → S.graph.IsTree → Height S (k+1) →
      ∃ s : Multiset (Shape k), Same S (half s) := by
  induction n with
  | zero =>
    intro S hs _ _
    have h := Fintype.card_pos_iff.mpr (show Nonempty S.V from ⟨S.root⟩)
    omega
  | succ n step =>
    intro S hs ht hh
    by_cases h : ∀ x, x=S.root
    · refine ⟨0,?_⟩
      rw [half,Multiset.toList_zero,build]
      exact single S h
    push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨b,hb,_⟩ := next_on ht.connected S.root x (ht.connected.pos_dist_of_ne hx.symm)
    obtain ⟨P,Q,e,a,_,hP,hQ,he⟩ := bisect ht hb
    obtain ⟨pa,qb⟩ := source_height e a ht hh
    have pos := Fintype.card_pos_iff.mpr (show Nonempty Q.V from ⟨Q.root⟩)
    obtain ⟨s,sp⟩ := step P (by omega) hP pa
    obtain ⟨v,vq⟩ := ih Q hQ qb
    have back : Same S (attach P Q) := ⟨e.symm,by rw [←a]; exact e.symm_apply_apply _⟩
    exact ⟨v ::ₘ s,same_trans back (same_trans (same_attach sp vq) (add_child s v))⟩

theorem encode (k : ℕ) (P : Pointed) (ht : P.graph.IsTree) (hh : Height P k) :
    ∃ v : Shape k, Same P (realize k v) := by
  induction k generalizing P with
  | zero =>
    refine ⟨(),single P (fun x => ?_)⟩
    exact (ht.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hh x))).symm
  | succ k ih =>
    exact root_decomposition k ih (Fintype.card P.V) P le_rfl ht hh

end D7.Geometry
