import D7.CentreSet

/-!
# Presentations at the center of a tree of odd diameter

If the diameter is 2n+3, the two rooted halves have height at most
n+1. The components hanging from their endpoints have height at most n.
-/

noncomputable section
open scoped Classical
open Sum SimpleGraph
namespace D7.Geometry
open Graph Edges

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A presentation includes the actual vertex labels of both centers. -/
structure Presentation (G : SimpleGraph V) (n : ℕ) where
  a : V
  b : V
  s : Multiset (Shape n)
  t : Multiset (Shape n)
  central : G.center = {a,b}
  edge : AtEdge G a b s t

theorem odd_diameter (ht : G.IsTree) (n : ℕ) (hd : G.diam=2*n+3) :
    G.radius=↑(n+2) ∧ Nonempty (Presentation G n) := by
  have h : G.diam=2*(n+1)+1 := by omega
  obtain ⟨a,b,x,y,hb,h1,h2,h3,h4⟩ := middle ht.connected (n+1) h
  obtain ⟨P,Q,e,ha,hb,hP,hQ,_⟩ := bisect ht hb
  let g : glue P.graph Q.graph P.root Q.root true ≃g G := e
  have ea : g (inl P.root)=a := ha
  have eb : g (inr Q.root)=b := hb
  rw [←ea] at h1 h3
  rw [←eb] at h2 h4
  have far := witnesses g ht.connected h1 h2 h3 h4
  have cen := centre_set g ht.connected h far
  rw [ea,eb] at cen
  obtain ⟨halfP,halfQ⟩ := radius_bounds g ht.connected h far
  obtain ⟨s,hs⟩ := encode (n+1) P hP halfP
  obtain ⟨t,ht'⟩ := encode (n+1) Q hQ halfQ
  change Multiset (Shape n) at s t
  change Same P (half s) at hs
  change Same Q (half t) at ht'
  obtain ⟨l,hl⟩ := hs
  obtain ⟨r,hr⟩ := ht'
  let f : (attach P Q).graph ≃g (whole s t).graph := joinIso l r hl hr
  have left : e.symm a = inl P.root := by rw [←ha]; exact e.symm_apply_apply _
  have right : e.symm b = inr Q.root := by rw [←hb]; exact e.symm_apply_apply _
  refine ⟨radius g ht.connected h far,⟨a,b,s,t,cen, e.symm.trans f,?_,?_⟩⟩
  · rw [RelIso.trans_apply,left]
    exact join_left l r hl hr
  rw [RelIso.trans_apply,right]
  exact join_right l r hl hr

theorem diameter_seven (ht : G.IsTree) (hd : G.diam=7) :
    G.radius=4 ∧ Nonempty (Presentation G 2) := by
  obtain ⟨h,p⟩ := odd_diameter ht 2 hd
  exact ⟨by norm_num at h; exact h,p⟩

end D7.Geometry
