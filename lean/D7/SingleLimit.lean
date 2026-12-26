import D7.SingleDivision

/-! # Constant term of the divided transverse comparison -/
noncomputable section
namespace D7.Single
open Trunk D7.Zero RowRec

variable {K : Type} [Field K] {y z a : K} {s t u v : Trunk.Side}

lemma start_band (y z : K) (t : Trunk.Side) :
    AtValue 0 (changeAt (varY K) (constY y) (constY z) (band t)) ((z-1)*bandSum y z t) := by
  rw [changeAt,bandSum,←Multiset.sum_map_mul_left]
  apply at_sum
  intro k _
  have w := kind_start y z k
  unfold rootChange rootMass
  simpa using (((at_literal 0 z).sub (RowRec.at_one 0)).mul w).div
    ((RowRec.at_one _).add ((at_var _).mul w)) (by simp)

lemma start_slope (z : K) (hy : y≠0) (s t : Trunk.Side) (i : Fin 3) :
    AtValue 0 (reducedSlope (varY K) (constY y) (constY z) s t i) (markLimit y z s t i) := by
  have e := ((start_edges z hy i (innerTable s t)).add (start_edges z hy 0 (sideTable t))).add
    ((start_root z hy i (centreType t)).mul (start_band y z t))
  unfold reducedSlope markLimit markValue
  convert e using 1
  rw [show parentBase y 0=1 from rfl]
  ring

lemma ambient_formula (x y z a : K) (s t : Trunk.Side) (i : Fin 3) :
    markedBase x y z a s t i =
    State.vertex x y ((1+x)*a) i * (axis x y z a i s).fst *
      (ground y i * (parentBase y i + x*edgeWeight y z (centreType t))) := by
  rw [markedBase,TrivSqZeroExt.fst_mul,ambient_terms]
  rcases State.states i with rfl|rfl|rfl <;> simp [State.vertex,parentTerm,parentBase,ground,varyingV]

def baseLimit (y a : K) (s : Trunk.Side) : Fin 3 → K :=
  ![y*plain y a s,0,a*chosen y s*y]

lemma start_base (z : K) (hy : y≠0) (r : RegularShares y a)
    (h : leaves s=0) (t : Trunk.Side) (i : Fin 3) :
    AtValue 0 (markedBase (varY K) (constY y) (constY z) (constY a) s t i)
      (baseLimit y a s i) := by
  have w := (at_var (0:K)).mul (kind_start y z (centreType t))
  have d := (RowRec.at_one (0:K)).add w
  have b := (at_literal (0:K) y).add w
  have n := axis_at hy h (ordinary_at y z a hy r s)
  have f := axis_at hy h (transit_zero y z a s 1)
  have q := axis_at hy h (third_at z hy r h)
  have g := ((RowRec.at_one (0:K)).add (at_var 0)).mul (at_literal 0 a)
  rw [ambient_formula]
  rcases State.states i with rfl|rfl|rfl
  · simpa [State.vertex,ground,parentBase,baseLimit] using ((at_literal 0 y).mul n).mul d
  · simpa [State.vertex,ground,parentBase,baseLimit] using
      ((at_var _).mul f).mul ((at_literal 0 y).mul d)
  simpa [State.vertex,ground,parentBase,baseLimit] using (g.mul q).mul b

theorem Free.first_mark (e : Free s t u v) :
    ∑ i, baseLimit formalY formalA s i *
      (markLimit formalY labelZ s t i-markLimit formalY labelZ u v i)=0 := by
  have h := e.reduce_marked fx fy fz fa regular formal_condition (varY_ne _)
  have f (i : Fin 3) := (start_base labelZ (varY_ne _) (formal_shares formalZ)
    e.bare t i).mul ((start_slope labelZ (varY_ne _) s t i).sub
    (start_slope labelZ (varY_ne _) u v i))
  rw [Fin.sum_univ_three] at h ⊢
  have k := ((f 0).add (f 1)).add (f 2)
  change AtValue 0 (_ + _ + _) (_ + _ + _) at k
  exact k.unique (h.symm ▸ (at_zero _))

end D7.Single
