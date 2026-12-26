import D7.RowRecCrossJet

/-!
# The selected weights at x=0

Distinct profiles separate the selected-centre events at the ordinary
base point. We may therefore cancel their difference in the rational
function field before specializing the transverse slope to x=-1.
-/

noncomputable section
open DualNumber Polynomial
namespace D7.RowRec
open D7.Zero (pin increment RatY varY constY embedY varY_ne
  formalY formalA formalZ labelZ JointField firstJet_coeff map_state actual_side
  side_expansion statePoly sideJet off_side on_side plain chosen centreW Oriented)
open Trunk (zeroRows widths leaves)

variable {K : Type} [Field K] (x y z a : K) {s t u v : Trunk.Side}

def jetBase : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom

lemma jetBase_value (d : DualNumber K) : jetBase d=d.fst := rfl

lemma transit_base (s : Trunk.Side) (i : Fin 3) :
    (transit x y z a s i).fst=State.upperThree x x y z ((1+x)*a) s i := by
  change jetBase (State.side (n:=2) (pin x) (varyingV x z) (pin y) (pin z) (varyingG x y a) s i)=_
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i]
  simp only [jetBase_value,varyingV,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    fst_eps,zero_mul,add_zero,D7.Zero.pin_fst]
  rfl

lemma transit_poly (s : Trunk.Side) (i : Fin 3) :
    (transit (varY K) (constY y) (constY z) (constY a) s i).fst =
      embedY K (statePoly y z a s i) := by
  rw [transit_base]
  change _=embedY K (State.side (n:=2) X X (C y) (C z) ((1+X)*C a) s i)
  rw [State.map_side _ _ _ _ _ _ (n:=2) s i,map_mul,map_add,map_one]
  rfl

lemma transit_at (hy : y≠0) (hs : leaves s=0) (i : Fin 3) :
    AtValue 0 (transit (varY K) (constY y) (constY z) (constY a) s i).fst
      (sideJet y z a 0 1 s i).fst := by
  have q := side_expansion y z a (D7.Zero.delta y) s i
  have he : eval 0 (statePoly y z a s i)=(sideJet y z a 0 1 s i).fst := by
    rw [←coeff_zero_eq_eval_zero,←(firstJet_coeff _).1,map_state,actual_side y z a hy hs,
      TrivSqZeroExt.fst_mul,D7.Zero.increment_fst,one_mul,q.main,q.constant]
  rw [transit_poly,←he]
  exact at_poly _ _

lemma preference_at {x y g : RatY K} {A B : Fin 3 → RatY K}
    {p q r : K} {f h : Fin 3 → K} (xx : AtValue 0 x p) (yy : AtValue 0 y q)
    (gg : AtValue 0 g r) (u : ∀ i, AtValue 0 (A i) (f i)) (v : ∀ i, AtValue 0 (B i) (h i)) :
    AtValue 0 (preference x y g A B) (preference p q r f h) :=
  gg.mul ((yy.mul (((u 2).mul (v 0)).sub ((u 0).mul (v 2)))).add
    (xx.mul (((u 2).mul (v 1)).sub ((u 1).mul (v 2)))))

lemma chosen_at (reg : D7.Zero.RegularShares y a) (s t : Trunk.Side) :
    preference 0 y a (fun i => (sideJet y z a 0 1 s i).fst)
      (fun i => (sideJet y z a 0 1 t i).fst)=y*(centreW y a s t-centreW y a t s) := by
  rw [preference,D7.Zero.centre_difference]
  simp only [off_side y z a reg,on_side y z a reg,TrivSqZeroExt.fst_mul,D7.Zero.pin_fst,
    D7.Zero.increment_fst]
  ring

def measured (s u : Trunk.Side) :=
  allocation (varY JointField) (constY formalY) (constY labelZ) s u

theorem measured_zero (m : Trunk.Match s t u v) (o : Oriented s t u v)
    (l : zeroRows s=zeroRows u) (r : zeroRows t=zeroRows v)
    (ne : widths s≠widths t) : measured s u=0 := by
  have base : formalY+formalA=labelZ*(1+formalA) := D7.Zero.tilt_condition D7.Zero.formalZ_ne
  have lift : constY formalY+constY formalA=constY labelZ*(1+constY formalA) := by
    simpa only [map_add,map_mul,map_one,RingHom.comp_apply,constY] using congrArg ((embedY JointField).comp C) base
  have hy : formalY≠0 := varY_ne _
  have h := joined_slant (transit_pair _ _ _ _ (trans_regular labelZ hy) m o l r)
    (transit_core (varY JointField) _ _ _ m lift)
  rw [D7.Zero.pin_fst,D7.Zero.pin_fst,varyingG,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,
    D7.Zero.pin_fst,fst_eps,zero_mul,add_zero] at h
  apply (mul_eq_zero.mp h).resolve_left
  have gg := ((at_one (0:JointField)).add (at_var 0)).mul (at_literal 0 formalA)
  rw [add_zero,one_mul] at gg
  apply (preference_at (at_var 0) (at_literal 0 formalY) gg
    (transit_at _ labelZ formalA hy o.right.1) (transit_at _ labelZ formalA hy o.right.2)).nonzero
  rw [chosen_at formalY labelZ formalA (D7.Zero.formal_shares formalZ)]
  exact mul_ne_zero hy (sub_ne_zero.mpr (D7.Zero.formal_distinct
    (.inr (fun eq => ne (o.sizesA.trans (eq.trans o.sizesB.symm))))))

end D7.RowRec
