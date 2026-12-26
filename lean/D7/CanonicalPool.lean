import D7.Anchor

/-!
# The unassigned forest as a well-defined invariant of the graph

The edge endpoints are characterized by the center. Their two
rooted-branch lists are unique up to simultaneous reversal. Thus
the summed multiset is independent of all choices in a presentation.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace D7.Geometry
open Graph Edges

variable {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B} {n : ℕ}

lemma iso_eccentricity (e : G ≃g H) (x : A) : H.eccent (e x)=G.eccent x := by
  change (⨆ v, H.edist (e x) v) = ⨆ y, G.edist x y
  rw [←Equiv.iSup_comp e.toEquiv]
  exact iSup_congr (fun y => e.edist_eq x y)

lemma iso_radius (e : G ≃g H) : H.radius=G.radius := by
  rw [SimpleGraph.radius,SimpleGraph.radius,←Equiv.iInf_comp e.toEquiv]
  exact iInf_congr (fun y => iso_eccentricity e y)

lemma iso_centre (e : G ≃g H) (x : A) : e x ∈ H.center ↔ x ∈ G.center := by
  rw [mem_center_iff,mem_center_iff,iso_eccentricity,iso_radius e]

variable (e : G ≃g H) (u : Presentation G n) (v : Presentation H n)

lemma centre_order :
    (e u.a=v.a ∧ e u.b=v.b) ∨ (e u.a=v.b ∧ e u.b=v.a) := by
  have a := (iso_centre e u.a).mpr (by rw [u.central]; simp)
  have b := (iso_centre e u.b).mpr (by rw [u.central]; simp)
  rw [v.central,Set.mem_insert_iff,Set.mem_singleton_iff] at a b
  have ne := e.injective.ne (is_edge u.edge).ne
  rcases a with a|a <;> rcases b with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (ne (a.trans b.symm)).elim

lemma push_edge : AtEdge H (e u.a) (e u.b) u.s u.t := by
  obtain ⟨f,ha,hb⟩ := u.edge
  exact ⟨e.symm.trans f,by rw [RelIso.trans_apply,e.symm_apply_apply,ha],
    by rw [RelIso.trans_apply,e.symm_apply_apply,hb]⟩

variable [Fintype A] [Fintype B]

omit [Fintype A] in
theorem iso_sides :
    (e u.a=v.a ∧ e u.b=v.b ∧ u.s=v.s ∧ u.t=v.t) ∨
    (e u.a=v.b ∧ e u.b=v.a ∧ u.s=v.t ∧ u.t=v.s) := by
  have h := push_edge e u
  rcases centre_order e u v with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at h
    exact Or.inl ⟨ha,hb,fixed_edge h v.edge⟩
  rw [ha,hb] at h
  exact Or.inr ⟨ha,hb,fixed_edge h (reverse_edge v.edge)⟩

omit [Fintype A] in
theorem iso_pool (e : G ≃g H) : u.s+u.t=v.s+v.t := by
  rcases iso_sides e u v with ⟨_,_,a,b⟩|⟨_,_,a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

/-- Outside the specified class the empty default carries no assertion. -/
def pool (G : SimpleGraph A) (n : ℕ) : Multiset (Shape n) :=
  if h : Nonempty (Presentation G n) then
    (Classical.choice h).s + (Classical.choice h).t
  else 0

omit [Fintype B] in
theorem pool_eq : pool G n = u.s+u.t := by
  rw [pool,dite_eq_left (show Nonempty (Presentation G n) from ⟨u⟩)]
  exact iso_pool _ u (RelIso.refl _)

theorem reduction (ht : G.IsTree) (ht' : H.IsTree)
    (hg : G.diam=2*n+3) (hh : H.diam=2*n+3) (he : EqualChromatic G H) :
    Nonempty (G ≃g H) ↔ pool G n = pool H n := by
  obtain ⟨p⟩ := (odd_diameter ht n hg).2
  obtain ⟨q⟩ := (odd_diameter ht' n hh).2
  rw [pool_eq p,pool_eq q]
  constructor
  · rintro ⟨f⟩
    exact iso_pool p q f
  intro same
  obtain ⟨f,_⟩ := allocation p.edge q.edge same he
  exact ⟨f⟩

theorem seven (ht : G.IsTree) (ht' : H.IsTree) (hg : G.diam=7) (hh : H.diam=7)
    (he : EqualChromatic G H) : Nonempty (G ≃g H) ↔ pool G 2 = pool H 2 :=
  reduction ht ht' hg hh he

end D7.Geometry
