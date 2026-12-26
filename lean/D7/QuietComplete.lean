import D7.QuietAlign
import D7.ZeroQuietUpper
import D7.StateDeepRecover
import D7.RowRecAdjacent

/-! # Two positive centres with only zero children -/
noncomputable section
namespace D7.Quiet
open Trunk State
open RowRec (group)

variable {s t u v : Side} {q : ℕ}

lemma minimum_width (h : zeroRows s≠0) :
    ∃ n : ℕ, 0<n ∧ above n s ∧ ¬ above (n+1) s := by
  obtain ⟨c,hc,g⟩ := Multiset.exists_min_image Multiset.card h
  exact ⟨c.card,zero_size hc,g,fun k => (Nat.lt_irrefl c.card) (k c hc)⟩

lemma Aligned.boundary (e : Aligned s t u v) (hq : 0<q)
    (a : above q s) (l : ¬above (q+1) s) (r : ¬above (q+1) t) :
    allChildren s t=allChildren u v := by
  have p := e.paired.noT.trans e.paired.noV.symm
  have d := e.direct_known
  obtain ⟨x,y,k⟩ := records e.toSingular d p e.paired.distinct
  obtain ⟨ns,nt⟩ := e.widths_eq
  apply e.toSingular.finish _ p
  apply remove_equal
  apply RowRec.adjacent (p:=q-1) k.reduce
  intro c hc
  have hp := (k.reduce.valid c hc).1
  have ng := remain_size hc
  have lo : ¬ c.card+2≤q := by
    intro f
    have hl : above (c.card+2) s := fun i hi => f.trans (a i hi)
    exact ng (e.toSingular.deep_recover e.paired.noT d e.left_label _ hp hl
      ((Zero.quiet_above ns).mp hl))
  have hi : ¬ q+1≤c.card := by
    intro f
    have g : ¬above c.card s := fun b => l (fun i hi => f.trans (b i hi))
    have w : ¬above c.card t := fun b => r (fun i hi => f.trans (b i hi))
    exact ng (Zero.quiet_past e.toSingular ns nt g w hp)
  omega

theorem Aligned.recover (e : Aligned s t u v) : allChildren s t=allChildren u v := by
  obtain ⟨q,hq,a,l⟩ := minimum_width e.ds
  by_cases b : above (q+1) t
  · obtain ⟨p,hp,g,r⟩ := minimum_width e.dt
    by_cases f : direct t=0
    · have k : q+1≤p := by
        obtain ⟨i,hi,eq⟩ := reaches g r
        exact (b i hi).trans_eq eq
      have h : ¬above (p+1) s := fun b => l (fun i hi => (by omega : q+1≤p+1).trans (b i hi))
      exact (add_comm _ _).trans (((e.turn f).boundary hp g r h).trans (add_comm _ _))
    exact Zero.quiet_upper e.toSingular e.paired.noT e.direct_known
      e.widths_eq.1 e.widths_eq.2 a l b f r g
  exact e.boundary hq a l b

theorem recover (m : Singular s t u v) (h : positive t=0) (ne : Trunk.leaves s≠Trunk.leaves t) :
    allChildren s t=allChildren u v := by
  rcases align m h ne with e|e
  · exact e.recover
  exact e.recover.trans (add_comm _ _)

end D7.Quiet
