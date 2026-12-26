import D7.PairScore

/-!
# Recurrences for the distance enumerator and for pairs counted by cuts
-/

noncomputable section
open scoped Classical
open SimpleGraph Sum Polynomial
namespace D7.Distance
open Graph Geometry Cuts

variable {A B : Type} [Fintype A] [Fintype B] {G : SimpleGraph A} {H : SimpleGraph B}
  {a : A} {b : B}

def fromRoot (G : SimpleGraph A) (x : A) : Poly :=
  ∑ u : A, (X:Poly)^G.dist x u

def ordered (G : SimpleGraph A) : Poly := ∑ x, fromRoot G x

lemma from_iso (e : G ≃g H) (x : A) : fromRoot G x = fromRoot H (e x) := by
  unfold fromRoot
  apply Fintype.sum_equiv e.toEquiv
  intro i
  exact congrArg ((X:Poly)^·) (e.dist_eq x i).symm

lemma ordered_iso (e : G ≃g H) : ordered G = ordered H := by
  unfold ordered
  exact Fintype.sum_equiv e.toEquiv _ _ (from_iso e)

lemma from_left (hc : (glue G H a b true).Connected) (x : A) :
    fromRoot (glue G H a b true) (inl x) =
    fromRoot G x + ((X:Poly)^(G.dist a x) * X)*fromRoot H b := by
  rw [fromRoot,Fintype.sum_sum_type,fromRoot,fromRoot,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun y _ => by rw [left_dist hc])
  apply Finset.sum_congr rfl
  intro y _
  rw [cross_dist hc,dist_comm (u:=x),pow_add,pow_succ]

lemma from_right (hc : (glue G H a b true).Connected) (x : B) :
    fromRoot (glue G H a b true) (inr x) =
    fromRoot H x + ((X:Poly)^(H.dist b x) * X)*fromRoot G a := by
  let f := flip G H a b true
  rw [from_iso f]
  exact from_left (f.connected_iff.mp hc) x

theorem ordered_join (hc : (glue G H a b true).Connected) :
    ordered (glue G H a b true) = ordered G + ordered H + 2*X*fromRoot G a*fromRoot H b := by
  rw [ordered,Fintype.sum_sum_type]
  simp only [from_left hc,from_right hc,Finset.sum_add_distrib,
    ←Finset.sum_mul]
  unfold ordered fromRoot
  ring

theorem mass_join :
    response (glue G H a b true) (inl a) beta =
      response G a beta * response H b beta := by
  rw [joined_sum]
  simp only [response,mass_sum,←Finset.mul_sum,←Finset.sum_mul]

theorem root_join :
    response (glue G H a b true) (inl a) rootMark =
      response G a rootMark * response H b beta +
      X*response G a beta * response H b rootMark := by
  rw [joined_sum]
  simp only [response,root_sum,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]

theorem pairs_join :
    response (glue G H a b true) (inl a) pairMark =
      response G a pairMark * response H b beta +
      response G a beta * response H b pairMark +
      2*X*response G a rootMark * response H b rootMark := by
  rw [joined_sum]
  simp only [response,pair_sum,Finset.sum_add_distrib]
  simp only [←Finset.mul_sum,←Finset.sum_mul]

def Correct (G : SimpleGraph A) (a : A) : Prop :=
  response G a beta=1 ∧ response G a rootMark=fromRoot G a ∧
    response G a pairMark=ordered G

lemma move (e : G ≃g H) (a : A) : Correct G a ↔ Correct H (e a) := by
  simp only [Correct,relabel _ e,from_iso e,ordered_iso e]

lemma correct_one : Correct one.graph one.root := by
  rw [Correct,fits_one beta,fits_one rootMark,fits_one pairMark]
  have hc : (Finset.univ : Finset one.V).card=1 := by exact Fintype.card_unit
  have zero (x y : one.V) : one.graph.dist x y=0 := by
    have same : x=y := Subsingleton.elim (α:=Unit) x y
    rw [same,dist_self]
  simp [leaf,beta,rootMark,pairMark,squares,close,weight,openSize,keepMass,
    ordered,fromRoot,zero,hc]

theorem attached (hc : (glue G H a b true).Connected)
    (h : Correct G a) (k : Correct H b) : Correct (glue G H a b true) (inl a) := by
  obtain ⟨ha,hb,hw⟩ := h
  obtain ⟨ka,kb,kw⟩ := k
  rw [Correct,mass_join,root_join,pairs_join,ha,hb,hw,ka,kb,kw,from_left hc,ordered_join hc]
  simp

end D7.Distance
