import D7.ZeroPrivateArm

/-!
# A positive head shared by every isolated zero

When the central edge is cut the new row contributes its shifted
linear form. The retained edge supplies the missing open variable.
Together these give the ordinary single-head transform on the new
row and all the zero children of the opposite centre.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.Hub

variable {K : Type} [CommRing K] (x : ℕ → K) {s t u v : Trunk.Side}

lemma private_close (h : Seat.Isolated s) :
    ∃ p : K[X][X], scaledClose x (scaledArm x s) = X*p ∧
      dropScale p = unheaded (ladder x) s * (X+C (RowRec.form x (privateList s))) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨C X,?_,?_⟩
    · simp [scaledArm,arm,scaledClose,phi_one]
    simp [drop_C,privateList,RowRec.form,unheaded]
  | cons b s ih =>
    have hb := all_bright h b (Multiset.mem_cons_self ..)
    have hs := isolated_tail h
    obtain ⟨p,hp,he⟩ := ih hs
    refine ⟨scaledClose x (scaledLimb x b)*p +
      scaledClose x (edgeVar (C (X:K[X]))*scaledLimb x b*scaledArm x s),?_,?_⟩
    · rw [scale_arm_cons x hb,add_mul,map_add,Hub.scalar,hp,
        mul_assoc (C (X : K[X][X])) (edgeVar (C (X:K[X]))),
        mul_assoc (C (X : K[X][X])) (_ * _),Hub.scalar]
      ring
    rw [map_add,map_mul,drop_limb x hb,he,drop_extra x hb hs]
    simp only [unheaded,Multiset.map_cons,Multiset.prod_cons,privateList,RowRec.form,
      Multiset.sum_cons,map_add]
    ring

def jointRows (s t : Trunk.Side) := privateList s ::ₘ zeroRows t

lemma private_peak (s t : Trunk.Side) :
    (X+C (C (RowRec.form x (privateList s)))) * peak (C ∘ x) t =
      X^leaves t * (RowRec.full x (jointRows s t)).map C := by
  rw [Hub.map_full]
  simp only [peak,jointRows,RowRec.full,Multiset.map_cons,RowRec.product_cons,map_form]
  ring

lemma private_eval (s : Trunk.Side) (h : leaves t≠0) :
    Hub.psi (ladder x) ((X+C (C (RowRec.form x (privateList s)))) * peak (C ∘ x) t) =
      rate (ladder x) (leaves t) * RowRec.F (leaves t) x (jointRows s t) := by
  rw [private_peak,positive_eval _ (Nat.pos_of_ne_zero h),rate,ite_eq_right h,RowRec.F]

lemma private_combination (a : K) (B : K[X][X]) :
    (X+C a) * Hub.psi (ladder x) B + Hub.psi (ladder x) (edgeVar X*B) =
      Hub.psi (ladder x) ((X+C (C a))*B) := by
  rw [←Hub.scalar,←map_add]
  apply congrArg
  rw [edgeVar,map_add]
  ring

lemma private_order (hs : Seat.Isolated s) (ht : leaves t ≠ 0) :
    ∃ w : K[X][X], ordered x s t = X*w ∧
      dropScale w = mass (ladder x) s * mass (ladder x) t *
        RowRec.F (leaves t) x (jointRows s t) := by
  obtain ⟨p,hp,he⟩ := private_close x hs
  refine ⟨p * scaledClose x (scaledArm x t) +
    scaledClose x (edgeVar (C (X:K[X])) * scaledArm x s * scaledArm x t),?_,?_⟩
  · change scaledClose x (scaledArm x s)*scaledClose x (scaledArm x t)+X*_ = _
    rw [hp,mul_add,mul_assoc]
    rfl
  rw [map_add,map_mul,he,scaledClose,kill_t _ _ _ _ drop_X,kill_t _ _ _ _ drop_X,
    scale_drop,Polynomial.map_mul,Polynomial.map_mul,drop_arm x hs,
    show (scaledArm x t).map dropScale = _ from rising_arm x t,
    show (edgeVar (C (X:K[X]))).map dropScale = edgeVar (X:K[X]) by
      rw [edgeVar,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,drop_C];rfl,
    Hub.scalar]
  let U := unheaded (ladder x) s
  let V := unheaded (ladder x) t
  have a : edgeVar (X:K[X]) * C U * (C V * peak (C ∘ x) t) =
      C (U*V) * (edgeVar X * peak (C ∘ x) t) := by rw [map_mul];ring
  rw [a,Hub.scalar,mass,mass,rate,ite_eq_left hs.1]
  have eq := (private_combination x (RowRec.form x (privateList s)) (peak (C ∘ x) t)).trans
    (private_eval x s ht)
  unfold U V
  linear_combination unheaded (ladder x) s * unheaded (ladder x) t * eq

end D7.Zero
