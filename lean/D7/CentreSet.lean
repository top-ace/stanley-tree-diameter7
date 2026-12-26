import D7.Middle

/-!
# The two vertices of minimum eccentricity

Every vertex has eccentricity r + 1 plus its distance to the nearer
root. This identifies the center in Mathlib's graph metric.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph

variable {V A B : Type} {G : SimpleGraph V} {L : SimpleGraph A} {R : SimpleGraph B}
  {a : A} {b : B} (e : glue L R a b true ≃g G) (hc : G.Connected) {r : ℕ}
  (hd : G.diam=2*r+1) (far : ∃ u v, L.dist u a=r ∧ R.dist b v=r)

include e hc hd far

theorem eccentricity (x : A) : G.eccent (e (inl x)) = ↑(L.dist x a+1+r) := by
  have conn := e.connected_iff.mpr hc
  obtain ⟨left,right⟩ := radius_bounds e hc hd far
  obtain ⟨_,v,_,hv⟩ := far
  apply le_antisymm
  · rw [eccent_le_iff]
    intro w
    rw [← (hc.preconnected _ w).coe_dist_eq_edist,ENat.natCast_le_natCast]
    obtain ⟨z,rfl⟩ := e.surjective w
    rw [e.dist_eq]
    cases z with
    | inl y =>
      rw [left_dist conn]
      have h := (left_connected conn).dist_triangle (u:=x) (v:=a) (w:=y)
      have := left y
      omega
    | inr y =>
      rw [cross_dist conn]
      have := right y
      omega
  have lo := edist_le_eccent (G:=G) (u:=e (inl x)) (v:=e (inr v))
  rw [←(hc.preconnected _ _).coe_dist_eq_edist,e.dist_eq,cross_dist conn,hv] at lo
  exact lo

lemma opposite (x : B) : G.eccent (e (inr x)) = ↑(R.dist x b+1+r) := by
  let g := (flip R L b a true).trans e
  have far' : ∃ v u, R.dist v b=r ∧ L.dist a u=r := by
    obtain ⟨u,v,hu,hv⟩ := far
    exact ⟨v,u,dist_comm.trans hv,dist_comm.trans hu⟩
  exact eccentricity g hc hd far' x

theorem radius : G.radius=↑(r+1) := by
  have : Nonempty V := hc.nonempty
  obtain ⟨u,h⟩ := exists_eccent_eq_radius (G:=G)
  apply le_antisymm
  · have hi := radius_le_eccent (G:=G) (u:=e (inl a))
    rw [eccentricity e hc hd far,dist_self] at hi
    simpa [Nat.add_comm] using hi
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [←h]
  cases x with
  | inl x => rw [eccentricity e hc hd far,ENat.natCast_le_natCast]; omega
  | inr x => rw [opposite e hc hd far,ENat.natCast_le_natCast]; omega

theorem centre_set : G.center = {e (inl a),e (inr b)} := by
  have conn := e.connected_iff.mpr hc
  ext u
  obtain ⟨x,rfl⟩ := e.surjective u
  rw [mem_center_iff,radius e hc hd far,Set.mem_insert_iff,Set.mem_singleton_iff,
    e.injective.eq_iff,e.injective.eq_iff]
  cases x with
  | inl x =>
    rw [eccentricity e hc hd far,ENat.natCast_inj]
    simp only [inl.injEq,reduceCtorEq,or_false,←(left_connected conn).dist_eq_zero_iff]
    omega
  | inr x =>
    rw [opposite e hc hd far,ENat.natCast_inj]
    simp only [inr.injEq,reduceCtorEq,false_or,←(right_connected conn).dist_eq_zero_iff]
    omega

end D7.Geometry
