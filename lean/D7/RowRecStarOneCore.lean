import D7.RowRecStarOneRoot

/-! # The exact joined evaluation on a single-spoke tree -/

noncomputable section
namespace D7.RowRec
open Trunk (leaves zeroRows direct)
open State (terminalProd starProd effective darkTerm upperThree)
open D7.Zero (darkThird)

variable {K : Type} [CommRing K] (x y z g : K) {s t u v : Trunk.Side}

def litBase (t : Trunk.Side) :=
  terminalProd x z (direct t) * (rootSet x y z 1 t * terminalProd x z (lowerTips t))

def edgeCore (s t : Trunk.Side) :=
  y * jointSet x y z g 1 s t * terminalProd x z (direct s) *
      (darkTerm x x y z g 1 x (oneRow s) + x*y^effective s*darkTerm x x y z g y x (oneRow s)) +
    g * jointSet x y z g y s t * starProd x y z (direct s) * darkThird x z y (oneRow s)

lemma star_joined (s : Trunk.Side) (ht : leaves t≠0) :
    State.scaledCore (n:=2) x x y z g s t =
      y*(upperThree x x y z g s 0+x*upperThree x x y z g s 1)*
        (upperThree x x y z g t 0+x*upperThree x x y z g t 1) +
      g*upperThree x x y z g s 2*(y*upperThree x x y z g t 0+x*upperThree x x y z g t 1) := by
  change State.joined x x y g (upperThree x x y z g s) (upperThree x x y z g t) = _
  simp [State.joined,State.vertex,State.transfer,Fin.sum_univ_three,State.no_third x x y z g ht]
  ring

lemma lit_joined (t : Trunk.Side) (k : K) :
    k*upperThree x x y z g t 0+x*upperThree x x y z g t 1 =
      litBase x y z t*headSet x y z g k t := by
  obtain ⟨a,b⟩ := State.upper_states x x y z g t
  rw [a,b,State.leftState,State.rightState,State.ordinaryTerm,State.ordinaryTerm,root_ordinary,
    litBase,headSet,darkSet,darkSet]
  ring

lemma edge_core (hs : leaves s=0) (ht : leaves t≠0) (h : (zeroRows s).card=1) :
    State.scaledCore (n:=2) x x y z g s t=fixedSet x y z s t*edgeCore x y z g s t := by
  have a := lit_joined x y z g t 1
  rw [one_mul] at a
  obtain ⟨l,r⟩ := State.upper_states x x y z g s
  rw [star_joined _ _ _ _ s ht,a,lit_joined,l,r,D7.Zero.third_formula _ _ _ _ hs,
    State.leftState,State.rightState,State.ordinaryTerm,State.ordinaryTerm,root_ordinary,
    hs,pow_zero,root_third,one_row h,Multiset.map_singleton,Multiset.map_singleton,
    Multiset.map_singleton,Multiset.prod_singleton,Multiset.prod_singleton,Multiset.prod_singleton,
    fixedSet,outerTips,terminal_add,terminal_add,litBase,edgeCore,jointSet,jointSet]
  ring

theorem OneSpoke.core (e : OneSpoke s t u v) [IsDomain K] (h : y*(1+x)+g=z*(1+x+g))
    (n : fixedSet x y z s t≠0) : edgeCore x y z g s t=edgeCore x y z g u v := by
  have k := e.trees.core x x y z g h
  rw [edge_core _ _ _ _ e.bare e.lit e.edge,edge_core _ _ _ _ e.bare' e.lit' e.right,←e.fixed] at k
  exact mul_left_cancel₀ n k

end D7.RowRec
