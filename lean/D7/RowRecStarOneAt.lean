import D7.RowRecStarOneCross

/-! # Regular specialization of the mixed endpoint terms -/

noncomputable section
namespace D7.RowRec
open Trunk (direct)
open State (terminalProd starProd effective darkTerm)
open D7.Zero (RatY)

variable {K : Type} [Field K] {r x y z g k : K} {U V Z G B : RatY K}

lemma AtValue.terminal_at (hx : AtValue r U x) (hz : AtValue r Z z) (c : Row) :
    AtValue r (terminalProd U Z c) (terminalProd x z c) :=
  at_product _ _ _ fun i _ => (at_one _).add (hx.mul (hz.pow i))

lemma AtValue.star_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z) (c : Row) :
    AtValue r (starProd U V Z c) (starProd x y z c) :=
  at_product _ _ _ fun i _ => hy.add (hx.mul (hz.pow i))

lemma AtValue.roots_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hk : AtValue r B k) (s : Trunk.Side) :
    AtValue r (rootSet U V Z B s) (rootSet x y z k s) :=
  at_product _ _ _ fun a _ => hk.add ((hx.mul (hy.pow a.1)).mul (hz.pow a.2))

lemma AtValue.darks_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (hk : AtValue r B k) (t : Trunk.Side) :
    AtValue r (darkSet U V Z G B t) (darkSet x y z g k t) :=
  at_product _ _ _ fun c _ => (hk.mul ((hx.terminal_at hz c).add
    ((hx.mul (hy.pow c.card)).mul (hx.terminal_at hz c)))).add
      (hg.mul (hx.star_at hy hz c))

lemma AtValue.joint_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (hk : AtValue r B k) (s t : Trunk.Side) :
    AtValue r (jointSet U V Z G B s t) (jointSet x y z g k s t) :=
  (hx.roots_at hy hz hk s).mul ((hk.mul (hx.darks_at hy hz hg (at_one _) t)).add
    (((hx.mul (hy.pow (effective t))).mul (hz.pow _)).mul (hx.darks_at hy hz hg hy t)))

lemma AtValue.mixed_at (hx : AtValue r U x) (hy : AtValue r V y) (hz : AtValue r Z z)
    (hg : AtValue r G g) (s t : Trunk.Side) :
    AtValue r (edgeMixed U V Z G s t) (edgeMixed x y z g s t) :=
  ((((hx.joint_at hy hz hg (at_one _) s t).mul
        ((at_one _).add (hx.mul (hy.pow (effective s))))).mul
      (hx.terminal_at hz (direct s))).mul (hx.star_at hy hz (oneRow s))).add
    ((((hx.joint_at hy hz hg hy s t).mul ((at_one _).add (hx.mul (hy.pow (spoke s-1))))).mul
      (hx.star_at hy hz (direct s))).mul (hx.terminal_at hz (oneRow s)))

end D7.RowRec
