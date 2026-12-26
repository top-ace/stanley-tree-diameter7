import D7.ZeroPairRecover
import D7.SingleData
import D7.RowRecHead

/-!
# The first surviving term of an isolated zero centre

The ordinary leading closure is zero. Keep its exact factor of the
scale, and read the quotient at the origin. Every positive neighbour
then contributes the coordinate of its own label, whether it is a
direct terminal or carries a row of terminals.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.Hub

def privateList (s : Trunk.Side) : Row := s.map label

variable {K : Type} [CommRing K] (x : ℕ → K)

def scaleMoments := (C : Polynomial K →+* Polynomial (Polynomial K)) ∘ ladder x
def scaledArm (s : Trunk.Side) := arm X (C X) (scaleMoments x) s
def scaledLimb (b : Limb) := sitting X (C X) (scaleMoments x) (tag b)
def scaledClose := Hub.phi X (C X) (scaleMoments x)

lemma scale_drop : dropScale ∘ scaleMoments x = ladder x := drop_y x

lemma scaled_down (b : Limb) :
    (scaledLimb x b).map dropScale = X^label b * C (base (ladder x) (row b)) := by
  rw [scaledLimb,sitting,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    base_term _ _ _ _ drop_X,scale_drop]
  rfl

lemma drop_limb {b : Limb} (hb : label b ≠ 0) :
    dropScale (scaledClose x (scaledLimb x b)) = localMass (ladder x) b := by
  rw [scaledClose,kill_t _ _ _ _ drop_X,scaled_down,scale_drop,mul_comm,Hub.scalar,Hub.psi,
    phi_power _ _ _ hb,localMass,rate,ite_eq_right hb,mul_comm]

lemma drop_arm {s : Trunk.Side} (h : Seat.Isolated s) :
    (scaledArm x s).map dropScale = C (unheaded (ladder x) s) := by
  change (arm X (C X) (C ∘ ladder x) s).map dropScale = _
  rw [rising_arm,peak,h.1,h.2]
  simp [RowRec.full,RowRec.product]

lemma scale_arm_cons {b : Limb} (hb : label b ≠ 0) (s : Trunk.Side) :
    scaledArm x (b ::ₘ s) = (C (scaledClose x (scaledLimb x b)) +
      C (X : K[X][X]) * edgeVar (C (X : Polynomial K)) * scaledLimb x b) * scaledArm x s := by
  rw [scaledArm,arm,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,attached,
    ite_eq_right (show (tag b).1 ≠ 0 from hb)]
  rfl

lemma drop_extra {b : Limb} (hb : label b ≠ 0) {s : Trunk.Side} (h : Seat.Isolated s) :
    dropScale (scaledClose x (edgeVar (C (X : Polynomial K)) * scaledLimb x b * scaledArm x s)) =
      localMass (ladder x) b * unheaded (ladder x) s * C (x (label b)) := by
  rw [scaledClose,kill_t _ _ _ _ drop_X,Polynomial.map_mul,Polynomial.map_mul,scaled_down,
    drop_arm x h,scale_drop]
  have ev : (edgeVar (C (X : Polynomial K))).map dropScale = edgeVar (X:Polynomial K) := by
    rw [edgeVar,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,drop_C]
    rfl
  rw [ev,show edgeVar (X:Polynomial K)*(X^label b*C (base (ladder x) (row b))) *
      C (unheaded (ladder x) s) =
      C (base (ladder x) (row b)*unheaded (ladder x) s)*shifted X (label b) by
        rw [map_mul,shifted]; ring,
    Hub.scalar,psi_shift _ _ _ (follow_ladder x) (Nat.pos_of_ne_zero hb),
    localMass,rate,ite_eq_right hb,Function.comp_apply]
  ring

lemma isolated_tail {b : Limb} {s : Trunk.Side} (h : Seat.Isolated (b ::ₘ s)) :
    Seat.Isolated s := by
  have hb := all_bright h b (Multiset.mem_cons_self ..)
  obtain ⟨a,e⟩ := h
  have hn : b≠0 := by intro k;subst b;exact hb (by simp [label])
  refine ⟨by simpa [leaves,hn,Ne.symm hn] using a,?_⟩
  by_cases k : row b=0 <;> simpa [zeroRows,children,k,hb] using e

end D7.Zero
