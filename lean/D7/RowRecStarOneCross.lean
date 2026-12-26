import D7.RowRecStarOneCore

/-!
# The two mixed products on the zero edge

After subtracting the terms with matching endpoint factors the
remaining expression is divisible by yg. Division takes place in the
field first, so the resulting identity survives at y=g=0.
-/

noncomputable section
namespace D7.RowRec
open Trunk (zeroRows direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (darkThird)

variable {K : Type} [Field K] (x y z g : K) {s t u v : Trunk.Side}

def edgeSame (s t : Trunk.Side) :=
  y * jointSet x y z g 1 s t * (1+x*y^spoke s)*(1+x*y^effective s*y) *
      terminalProd x z (bareLabels s) -
    g * jointSet x y z g y s t * (y+x) * starProd x y z (bareLabels s)

def edgeMixed (s t : Trunk.Side) :=
  jointSet x y z g 1 s t * (1+x*y^effective s) *
      terminalProd x z (direct s) * starProd x y z (oneRow s) +
    jointSet x y z g y s t * (1+x*y^(spoke s-1)) *
      starProd x y z (direct s) * terminalProd x z (oneRow s)

lemma edge_split (h : (zeroRows s).card=1) (t : Trunk.Side) :
    edgeCore x y z g s t=edgeSame x y z g s t + y*g*edgeMixed x y z g s t := by
  rw [edgeCore,darkTerm,darkTerm,darkThird,edgeSame,edgeMixed,bareLabels,
    terminal_add,star_add,←oneRow,←spoke]
  have r : y * y^(spoke s-1) = y^spoke s := by
    rw [←pow_succ',Nat.sub_add_cancel (spoke_positive h)]
  linear_combination -g*x*jointSet x y z g y s t * starProd x y z (direct s) *
    terminalProd x z (oneRow s) * r

lemma OneSpoke.same (e : OneSpoke s t u v) :
    edgeSame x y z g s t=edgeSame x y z g u v := by
  rw [edgeSame,edgeSame,e.joint,e.joint,e.spoke_eq,e.effective_eq,e.bare_labels]

theorem OneSpoke.mixed (e : OneSpoke s t u v) (h : y*(1+x)+g=z*(1+x+g))
    (n : fixedSet x y z s t≠0) (hy : y≠0) (hg : g≠0) :
    edgeMixed x y z g s t=edgeMixed x y z g u v := by
  have k := e.core x y z g h n
  rw [edge_split _ _ _ _ e.edge,edge_split _ _ _ _ e.right,e.same] at k
  exact mul_left_cancel₀ (mul_ne_zero hy hg) (add_left_cancel k)

end D7.RowRec
