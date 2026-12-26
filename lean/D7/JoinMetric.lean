import D7.RootedIso

/-!
# Exact graph distances across a single joining edge

An integer-valued function increasing by at most one at every step
gives a lower bound on the length of a walk. Use the distance from
one chosen vertex on its half, then the bridge and the distance from
the opposite root on the other half.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

lemma walk_bound {V : Type} {G : SimpleGraph V} (f : V → ℕ)
    (step : ∀ u v, G.Adj u v → f v ≤ f u + 1) {x y : V} (p : G.Walk x y) :
    f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    rw [Walk.length_cons]
    have e := step _ _ h
    omega

lemma bound {V : Type} {G : SimpleGraph V} (hg : G.Connected) (f : V → ℕ)
    (step : ∀ u v, G.Adj u v → f v ≤ f u + 1) (x y : V) :
    f y ≤ f x + G.dist x y := by
  obtain ⟨p,e⟩ := hg.exists_walk_length_eq_dist x y
  rw [←e]
  exact walk_bound f step p

lemma step_dist {A : Type} {G : SimpleGraph A} (x : A) {y z : A} (h : G.Adj y z) :
    G.dist x z ≤ G.dist x y + 1 := by
  have e := h.diff_dist_adj (u:=x)
  omega

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {a : A} {b : B}

lemma left_connected (hc : (glue G H a b true).Connected) : G.Connected := by
  have : Nonempty A := ⟨a⟩
  exact ⟨fun x y => (left_iff G H a b true x y).mp (hc.preconnected _ _)⟩

lemma right_connected (hc : (glue G H a b true).Connected) : H.Connected := by
  have : Nonempty B := ⟨b⟩
  exact ⟨fun x y => (right_iff G H a b true x y).mp (hc.preconnected _ _)⟩

def measure (G : SimpleGraph A) (H : SimpleGraph B) (a : A) (b : B) (x : A) :
    A ⊕ B → ℕ
  | inl u => G.dist x u
  | inr v => G.dist x a + 1 + H.dist b v

lemma measure_step (x : A) (u v : A ⊕ B) (h : (glue G H a b true).Adj u v) :
    measure G H a b x v ≤ measure G H a b x u + 1 := by
  cases u with
  | inl u =>
    cases v with
    | inl v => exact step_dist x (G:=G) h
    | inr v =>
      obtain ⟨_,rfl,rfl⟩ := h
      simp [measure]
  | inr u =>
    cases v with
    | inl v =>
      obtain ⟨_,rfl,rfl⟩ := h
      simp [measure]
      omega
    | inr v =>
      have e := step_dist b (G:=H) (y:=u) (z:=v) h
      simp only [measure]
      omega

lemma left_dist (hc : (glue G H a b true).Connected) (x y : A) :
    (glue G H a b true).dist (inl x) (inl y) = G.dist x y := by
  let f : G →g glue G H a b true := ⟨inl,fun h => h⟩
  have lo := bound hc _ (measure_step x) (inl x) (inl y)
  simp only [measure,dist_self,zero_add] at lo
  exact le_antisymm (f.dist_le ((left_connected hc).preconnected x y)) lo

lemma right_dist (hc : (glue G H a b true).Connected) (x y : B) :
    (glue G H a b true).dist (inr x) (inr y) = H.dist x y := by
  let f := flip G H a b true
  rw [←f.dist_eq]
  exact left_dist (f.connected_iff.mp hc) x y

theorem cross_dist (hc : (glue G H a b true).Connected) (x : A) (y : B) :
    (glue G H a b true).dist (inl x) (inr y) = G.dist x a + 1 + H.dist b y := by
  have lo := bound hc _ (measure_step x) (inl x) (inr y)
  simp only [measure,dist_self,zero_add] at lo
  refine le_antisymm ?_ lo
  have h := hc.dist_triangle (u:=inl x) (v:=inl a) (w:=inr b)
  have h' := hc.dist_triangle (u:=inl x) (v:=inr b) (w:=inr y)
  have e : (glue G H a b true).dist (inl a) (inr b) = 1 :=
    dist_eq_one_iff_adj.mpr ⟨rfl,rfl,rfl⟩
  rw [left_dist hc,e] at h
  rw [right_dist hc] at h'
  omega

end D7.Geometry
