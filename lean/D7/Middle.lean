import D7.RootedHeight

/-!
# The middle of a diametral path

An odd diameter gives two adjacent vertices with witnesses on opposite
sides. Cutting there produces rooted trees of the required heights.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {V : Type} {G : SimpleGraph V}

lemma split_path (hc : G.Connected) (x y : V) (k : ℕ) (hk : k ≤ G.dist x y) :
    ∃ u, G.dist x u=k ∧ k+G.dist u y=G.dist x y := by
  induction k generalizing x with
  | zero => exact ⟨x,dist_self,zero_add _⟩
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := next_on hc x y (by omega)
    obtain ⟨u,h1,h2⟩ := ih z (by omega)
    have a := hc.dist_triangle (u:=x) (v:=z) (w:=u)
    have b := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    rw [dist_eq_one_iff_adj.mpr hz] at a
    exact ⟨u,by omega,by omega⟩

lemma middle (hc : G.Connected) (r : ℕ) (hd : G.diam=2*r+1) :
    ∃ a b x y, G.Adj a b ∧ G.dist x a=r ∧ G.dist x b=r+1 ∧
      G.dist a y=r+1 ∧ G.dist b y=r := by
  have : Nonempty V := hc.nonempty
  obtain ⟨x,y,h⟩ := exists_dist_eq_diam (G:=G)
  obtain ⟨a,hx,hy⟩ := split_path hc x y r (by omega)
  obtain ⟨b,adj,hb⟩ := next_on hc a y (by omega)
  have u := hc.dist_triangle (u:=x) (v:=a) (w:=b)
  have v := hc.dist_triangle (u:=x) (v:=b) (w:=y)
  rw [dist_eq_one_iff_adj.mpr adj] at u
  exact ⟨a,b,x,y,adj,hx,by omega,by omega,by omega⟩

variable {A B : Type} {L : SimpleGraph A} {R : SimpleGraph B} {a : A} {b : B}
    (e : glue L R a b true ≃g G) (hc : G.Connected)
include e hc

lemma closer_left (x : A) :
    G.dist (e (inl x)) (e (inl a)) = L.dist x a ∧
    G.dist (e (inl x)) (e (inr b)) = L.dist x a+1 := by
  have h := e.connected_iff.mpr hc
  rw [e.dist_eq,e.dist_eq,left_dist h,cross_dist h,dist_self,add_zero]
  exact ⟨rfl,rfl⟩

lemma closer_right (x : B) :
    G.dist (e (inr x)) (e (inl a)) = R.dist b x+1 ∧
    G.dist (e (inr x)) (e (inr b)) = R.dist b x := by
  have h := e.connected_iff.mpr hc
  rw [e.dist_eq,e.dist_eq,dist_comm,cross_dist h,right_dist h,dist_self,zero_add,dist_comm (u:=x)]
  omega

lemma witnesses {x y : V} {r : ℕ}
    (hx : G.dist x (e (inl a))=r) (hx' : G.dist x (e (inr b))=r+1)
    (hy : G.dist (e (inl a)) y=r+1) (hy' : G.dist (e (inr b)) y=r) :
    ∃ u v, L.dist u a=r ∧ R.dist b v=r := by
  rw [dist_comm] at hy hy'
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  cases u with
  | inr z =>
    have := closer_right e hc z
    omega
  | inl u =>
    cases v with
    | inl z =>
      have := closer_left e hc z
      omega
    | inr v =>
      exact ⟨u,v,(closer_left e hc u).1.symm.trans hx,
        (closer_right e hc v).2.symm.trans hy'⟩

lemma radius_bounds {r : ℕ} (hd : G.diam=2*r+1)
    (far : ∃ u v, L.dist u a=r ∧ R.dist b v=r) :
    (∀ x, L.dist a x≤r) ∧ (∀ y, R.dist b y≤r) := by
  have h := e.connected_iff.mpr hc
  have hn := ediam_ne_top_of_diam_ne_zero (by omega : G.diam≠0)
  obtain ⟨u,v,hu,hv⟩ := far
  constructor
  · intro x
    have hi := dist_le_diam hn (u:=e (inl x)) (v:=e (inr v))
    rw [e.dist_eq,cross_dist h,hv,dist_comm (u:=x)] at hi
    omega
  intro y
  have hi := dist_le_diam hn (u:=e (inl u)) (v:=e (inr y))
  rw [e.dist_eq,cross_dist h,hu] at hi
  omega

end D7.Geometry
