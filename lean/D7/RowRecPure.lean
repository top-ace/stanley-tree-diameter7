import D7.RowRecFlat
import D7.PureReduction

/-!
# Double stars with no positive child

Equal constant profiles are the last case of the pure reduction.
All direct terminal lists needed for the first centre coefficient
come from branching centres. The side assignment can be reversed.
-/

noncomputable section
open SimpleGraph
namespace D7.RowRec
open Trunk (positive zeroRows children direct allChildren nu)

variable {s t u v : Trunk.Side}

lemma bare_bright (h : Pure.Bare s) :
    Deck.bright s=(direct s).map fun i => (i,(0:Row)) := by
  have eq : (s.filter fun b => Trunk.label b≠0)=s.filter fun b => Trunk.row b=0 := by
    apply Multiset.filter_congr
    intro b hb
    have r := Pure.proper_shape h hb
    constructor
    · exact fun hl => by_contra fun hn => hl (r.2 hn)
    · intro hr hl
      exact r.1 (by rw [Trunk.simple_eq hr,hl,Multiset.replicate_zero])
  rw [Deck.bright,direct,Pure.active_full h.1,eq,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro b hb
  exact Prod.ext rfl (Multiset.mem_filter.mp hb).2

lemma pure_central (e : Pure.Aligned s t u v)
    (hs : 2≤(children s).card) (ht : 2≤(children t).card) : CentralData s t u v := by
  refine ⟨e.toMatch,e.a.1,e.b.1,e.c.1,e.d.1,?_⟩
  have same : brightPair s t=brightPair u v := by
    rw [brightPair,brightPair,bare_bright e.a,bare_bright e.b,bare_bright e.c,bare_bright e.d]
    rcases State.branching_centres e.toMatch with ⟨a,b⟩|⟨a,b⟩
    · rw [a.2 hs,b.2 ht]
    rw [a.2 hs,b.2 ht,add_comm]
  rw [same]
  exact fun _ _ => rfl

lemma pure_exceptional (e : Pure.Aligned s t u v) (h : Pure.Exceptional s t) :
    allChildren s t=allChildren u v := by
  obtain ⟨m,p,hm,hp,ha,hb,_⟩ := h
  have hs : 2≤(children s).card := by rw [Zero.child_count_pure e.a.2,Circle.flat_card ha]; exact hm
  have ht : 2≤(children t).card := by rw [Zero.child_count_pure e.b.2,Circle.flat_card hb]; exact hm
  have hu : Circle.Flat (zeroRows u) m p := e.leftW.symm.trans ha
  have hv : Circle.Flat (zeroRows v) m p := e.rightW.symm.trans hb
  apply Pure.apply_joint e
  exact (pure_central e hs ht).flat_equal ha hb hu hv hm (by omega)
    (fun _ => Pure.N_eq e (.inl hs) (.inl ht))

theorem pure_aligned (e : Pure.Aligned s t u v) : allChildren s t=allChildren u v := by
  by_cases h : Pure.Exceptional s t
  · exact pure_exceptional e h
  exact Pure.pure_except e h

theorem pure_match (e : Trunk.Match s t u v) (n : nu s t=2)
    (z : positive s+positive t=0) : allChildren s t=allChildren u v := by
  rcases Pure.align e n z with a|a
  · exact pure_aligned a
  exact (pure_aligned a).trans (add_comm _ _)

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7) (e : Trunk.OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,n,z⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [Trunk.graph_criterion hg hh hd e,Trunk.childPool_eq p,Trunk.childPool_eq q]
  exact pure_match (Trunk.observations hg hh hd e p q) n z

end D7.RowRec
