import D7.RowRecNatural

/-!
# Taking the residue as an ordinary polynomial specialization

Set y_1=1 and y_i=d w_i for i≥2. In the cleared expression every
coefficient is polynomial in d, so agreement at nonzero integer values
gives agreement at zero even over a general rational coefficient domain.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R]

structure UnitsAt (R : Type) [CommRing R] where
  w : ℕ → R
  b : ℕ → R
  unit : ∀ i, w i*b i=1

def dial (P : UnitsAt R) (d u : R) : Frame R where
  d := d
  u := u
  x := fun i => (if i=0 then 0 else if i=1 then d*P.w 2 else P.w (i+1)*P.b i)-u
  y := fun i => if i=1 then 1 else d*P.w i
  b := fun i => if i=0 then 0 else if i=1 then d else P.b i
  w := P.w

def experiment (P : UnitsAt R) (d e u : R) (unit : d*e=1) : Machine.Model R where
  u := u
  y := (dial P d u).y
  b := fun i => if i=0 then 0 else if i=1 then 1 else e*P.b i
  inv := by
    intro i hi
    by_cases h : i=1
    · simp [dial,h]
    · simp only [dial,ite_eq_right h,ite_eq_right hi.ne']
      rw [mul_mul_mul_comm,unit,P.unit,one_mul]

lemma dial_realized [Nontrivial R] (P : UnitsAt R) (d e u : R) (unit : d*e=1) :
    Realizes (experiment P d e u unit) (dial P d u) := by
  refine ⟨left_ne_zero_of_mul (show d*e≠0 by rw [unit]; exact one_ne_zero),rfl,?_,rfl,?_,?_⟩
  · funext i
    by_cases h₀ : i=0
    · subst i; simp [dial,coord,experiment]
    by_cases h₁ : i=1
    · subst i; simp [dial,coord,experiment]
    simp only [coord,experiment,dial,ite_eq_right h₀,ite_eq_right h₁,
      ite_eq_right (by omega : i+1≠1)]
    rw [mul_mul_mul_comm,unit,one_mul]
  · intro i
    simp only [experiment,dial]
    split_ifs <;> simp [←mul_assoc,unit]
  · intro i hi
    simp [experiment,dial,show i≠1 by omega]

def UnitsAt.up (P : UnitsAt R) : UnitsAt R[X] where
  w := C ∘ P.w
  b := C ∘ P.b
  unit := fun i => by simp only [Function.comp_apply,←map_mul,P.unit,map_one]

lemma dial_eval (P : UnitsAt R) (d u : R) :
    (dial P.up X (C u)).changeRing (evalRingHom d)=dial P d u := by
  have he : ∀ a : R, evalRingHom d (C a)=a := fun _ => eval_C
  have hx : evalRingHom d X=d := eval_X
  have hite (p : Prop) [Decidable p] (a b : R[X]) :
      evalRingHom d (if p then a else b)=if p then evalRingHom d a else evalRingHom d b := by
    split <;> rfl
  unfold Frame.changeRing dial UnitsAt.up
  simp only [Function.comp_def,he,hx,map_sub,hite,map_zero,map_mul,map_one]

variable {s t u v : Trunk.Side}

theorem CentralData.boundary [IsDomain R] [CharZero R] [Algebra ℚ R]
    (e : CentralData s t u v) (P : UnitsAt R) (r : R) :
    whole (dial P 0 r) (Trunk.zeroRows s) (Trunk.zeroRows t) (buds s) (buds t)=
      whole (dial P 0 r) (Trunk.zeroRows u) (Trunk.zeroRows v) (buds u) (buds v) := by
  let f (a b : Trunk.Side) :=
    whole (dial P.up X (C r)) (Trunk.zeroRows a) (Trunk.zeroRows b) (buds a) (buds b)
  have spec (a b : Trunk.Side) (d : R) :
      eval d (f a b)=whole (dial P d r) (Trunk.zeroRows a) (Trunk.zeroRows b) (buds a) (buds b) := by
    change evalRingHom d (f a b)=_
    rw [show f a b=whole (dial P.up X (C r)) (Trunk.zeroRows a) (Trunk.zeroRows b)
      (buds a) (buds b) from rfl,whole_cast,dial_eval]
  have eq : f s t=f u v := by
    apply eq_of_infinite_eval_eq
    let a := fun n : ℕ => algebraMap ℚ R ((n+1:ℕ):ℚ)
    have inj : Function.Injective a :=
      (algebraMap ℚ R).injective.comp (Nat.cast_injective.comp Nat.succ_injective)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change eval (a n) (f s t)=eval (a n) (f u v)
    rw [spec,spec]
    have hn : ((n+1:ℕ):ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply e.correction (dial_realized P (a n)
      (algebraMap ℚ R (((n+1:ℕ):ℚ)⁻¹)) r _)
    unfold a
    rw [←map_mul,mul_inv_cancel₀ hn,map_one]
  rw [←spec,←spec,eq]

end D7.RowRec
