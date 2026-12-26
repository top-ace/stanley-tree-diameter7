import D7.ReturnLayers

/-!
# No vacuous sides at diameter seven

If no child survives on one side after the second pruning, every
vertex of that half is within distance two of its centre.  The other
centre would then have eccentricity at most three.
-/
noncomputable section
open scoped Classical
open SimpleGraph Sum
namespace D7.Trunk
open Graph Geometry Edges Cuts

lemma at_one (k : ℕ) : Height one k := by
  intro x
  have he : x=one.root := @Subsingleton.elim Unit _ x ()
  rw [he,dist_self]
  omega

lemma on_build {α : Type} (k : ℕ) (f : α → Pointed) (l : List α)
    (hs : ∀ x ∈ l, (f x).graph.Connected → Height (f x) k)
    (hc : (build f l).graph.Connected) : Height (build f l) (k+1) := by
  induction l with
  | nil => exact at_one _
  | cons b l ih =>
    let P := build f l
    let Q := f b
    change (glue P.graph Q.graph P.root Q.root true).Connected at hc
    have left : Height P (k+1) :=
      ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (left_connected hc)
    have right : Height Q k := hs b (List.mem_cons_self ..) (right_connected hc)
    intro v
    change P.V ⊕ Q.V at v
    change (glue P.graph Q.graph P.root Q.root true).dist (inl P.root) v ≤ k+1
    cases v with
    | inl x =>
      rw [left_dist hc]
      exact left x
    | inr y =>
      rw [cross_dist hc,dist_self]
      have := right y
      omega

lemma shape_height (n : ℕ) (v : Shape n) (hc : (realize n v).graph.Connected) :
    Height (realize n v) n := by
  induction n with
  | zero => exact at_one _
  | succ n ih =>
    change Multiset (Shape n) at v
    exact on_build n (realize n) v.toList (fun a _ => ih a) hc

lemma upper (s : Side) (hc : (half (n:=2) s).graph.Connected) : Height (half (n:=2) s) 3 :=
  on_build 2 (realize 2) s.toList (fun b _ => shape_height 2 b) hc

lemma shallow_limb {b : Limb} (h : row b=0) (hc : (realize 2 b).graph.Connected) :
    Height (realize 2 b) 1 := by
  refine on_build 0 (realize 1) b.toList ?_ hc
  intro t ht _
  change Star at t
  have he : t=0 := by
    by_contra hn
    have hmem : t.card ∈ row b :=
      Multiset.mem_map.mpr ⟨t,Multiset.mem_filter.mpr ⟨Multiset.mem_toList.mp ht,hn⟩,rfl⟩
    rw [h] at hmem
    exact Multiset.notMem_zero _ hmem
  subst t
  change Height (build (realize 0) (Multiset.toList (0 : Multiset (Shape 0)))) 0
  rw [Multiset.toList_zero,build]
  exact at_one _

lemma shallow {s : Side} (h : children s=0) (hc : (half (n:=2) s).graph.Connected) :
    Height (half (n:=2) s) 2 := by
  refine on_build 1 (realize 2) s.toList ?_ hc
  intro b hb
  change Limb at b
  apply shallow_limb
  by_contra hn
  have hm : b ∈ children s := Multiset.mem_filter.mpr ⟨Multiset.mem_toList.mp hb,hn⟩
  rw [h] at hm
  exact Multiset.notMem_zero _ hm

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem first_alive {s t : Side} {a b : V} (h : G.IsTree) (hd : G.diam=7)
    (e : AtEdge (n:=2) G a b s t) : Alive s := by
  intro hn
  obtain ⟨f,_,fb⟩ := e
  let P := half (n:=2) s
  let Q := half (n:=2) t
  have hc : (glue P.graph Q.graph P.root Q.root true).Connected := f.connected_iff.mp h.connected
  have l := shallow hn (left_connected hc)
  have r := upper t (right_connected hc)
  have hi : G.eccent b ≤ ↑(3:ℕ) := by
    rw [eccent_le_iff]
    intro x
    rw [←(h.connected.preconnected _ _).coe_dist_eq_edist,ENat.natCast_le_natCast,←f.dist_eq,fb]
    change (glue P.graph Q.graph P.root Q.root true).dist (inr Q.root) (f x) ≤ 3
    generalize f x = z
    change P.V ⊕ Q.V at z
    cases z with
    | inl y =>
      rw [dist_comm,cross_dist hc,dist_comm (u:=y),dist_self,add_zero]
      exact Nat.add_le_add_right (l y) _
    | inr y =>
      rw [right_dist hc]
      exact r y
  have hh := (radius_le_eccent (G:=G) (u:=b)).trans hi
  rw [(diameter_seven h hd).1] at hh
  norm_num at hh

theorem both_alive (h : G.IsTree) (hd : G.diam=7) (p : Presentation G 2) :
    Alive p.s ∧ Alive p.t :=
  ⟨first_alive h hd p.edge,first_alive h hd (reverse_edge p.edge)⟩

lemma cuts_of_presentation (p : Presentation G 2) :
    invariant G=cutTable p.s p.t := by
  obtain ⟨f,_,_⟩ := p.edge
  exact (iso_invariant f).trans (all_subgraphs p.s p.t)

theorem compared_cuts (h : G.IsTree) (h' : H.IsTree) (e : EqualChromatic G H)
    (p : Presentation G 2) (q : Presentation H 2) :
    cutTable p.s p.t=cutTable q.s q.t := by
  rw [←cuts_of_presentation,←cuts_of_presentation]
  exact (Distance.cuts_iff h h').mp e

end D7.Trunk
