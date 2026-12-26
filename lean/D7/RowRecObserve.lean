import D7.RowRecSurface

/-!
# Reading a homogeneous family against the actual marked shifts

Expand in E before specializing the coefficient ring. This retains
the original support even when some coefficients vanish in the new
ring. The two linear readings correspond to the ordinary centre and
to the marked difference of a layer.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open Symbol (Head model ask)
open Seat (signal responseAt)
open Trunk (zeroRows leaves)

def realized (D : FormPair) : Symbol.Dual := D.map (mapRingHom place)

lemma realized_difference (W U : Side) :
    realized (discrepancy W U) =
      Seat.H W*C ((Seat.H U).coeff 0) - Seat.H U*C ((Seat.H W).coeff 0) := by
  rw [realized,discrepancy_map]
  have eq : translatedZed (place ∘ formalZed) = coord model := by
    funext i
    have hp : place (formalZed i)=Pole.z i := MvPolynomial.aeval_X _ _
    rw [translatedZed,Function.comp_apply,hp,coord,Pole.z_eq]
    simp [model,add_comm]
  rw [eq]
  rfl

def closing (D : FormPair) (q : Symbol.Dual) := Hub.psi model.y (realized D*q)

lemma closing_formula (D : FormPair) (q : Symbol.Dual) :
    closing D q = ∑ d∈D.support, (D.coeff d).map place*ask d q := by
  rw [closing,realized]
  nth_rw 1 [as_sum_support_C_mul_X_pow D]
  rw [Polynomial.map_sum,Finset.sum_mul,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,mul_assoc,Hub.scalar]
  rfl

lemma head_finset {I : Type} {n : ℕ} {f : I → Symbol.Poly} {g : I → Pole.Laurent}
    (S : Finset I) (e : ∀ i∈S, Head (f i) n (g i)) :
    Head (∑ i∈S, f i) n (∑ i∈S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Head]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (e i (Finset.mem_insert_self ..)).add (ih fun j hj => e _ (Finset.mem_insert_of_mem hj))

variable {D : FormPair} {n j : ℕ} {A B : Deck.Bag}

lemma FormLayer.read (L : FormLayer D n) (q : Symbol.Dual) (w : ℕ → Pole.Laurent)
    (h : ∀ d, 0<d → Head (ask d q) j (w d)) :
    Head (closing D q) (n+j) (readFace D n w) := by
  rw [closing_formula,readFace]
  apply head_finset
  intro d hd
  have a : Head ((D.coeff d).map place) n (place (face D n d)) :=
    ⟨natDegree_map_le.trans (L.bound d hd),coeff_map _ _⟩
  exact a.mul (h d (L.pos d hd))

lemma FormLayer.ordinary (L : FormLayer D n) : Head (closing D 1) n (readFace D n Pole.y) := by
  apply L.read (j:=0)
  intro d hd
  rw [←Seat.H_empty,Seat.ask_empty d hd]
  exact Symbol.head_C _

lemma mark_head (a : Pole.Layer j A) (b : Pole.Layer j B) (d : ℕ) :
    Head (Seat.markShift d A B) (j+1) (responseAt A B d) := by
  rw [Seat.shift_response]
  simpa only [zero_add,responseAt] using (Seat.shifted_head a b (d+1)).next.add (Seat.shifted_head a b d).shift

lemma FormLayer.mark (L : FormLayer D n) (a : Pole.Layer j A) (b : Pole.Layer j B) :
    Head (closing D (signal A B)) (n+(j+1)) (readFace D n (responseAt A B)) := by
  apply L.read
  intro d _
  rw [signal,FD.delta,Seat.ask_sub,Seat.ask_total,Seat.ask_total]
  exact mark_head a b d

variable {s t : Trunk.Side}

lemma closing_equation (l : leaves s=0) (r : leaves t=0) (e : Seat.mixedEq s t 0 A B) :
    Seat.G t*closing (discrepancy (zeroRows s) (zeroRows t)) (signal A B)=
    closing (discrepancy (zeroRows s) (zeroRows t)) 1 * Seat.act t A B := by
  have h := e
  rw [Seat.mixedEq,mul_zero,zero_add,sub_eq_zero] at h
  have k (q : Symbol.Dual) :
      closing (discrepancy (zeroRows s) (zeroRows t)) q =
        (Seat.H (zeroRows t)).coeff 0 * Hub.psi model.y (Seat.start s*q) -
        (Seat.H (zeroRows s)).coeff 0 * Hub.psi model.y (Seat.start t*q) := by
    rw [closing,realized_difference,Seat.start_zero l,Seat.start_zero r]
    rw [←Hub.scalar,←Hub.scalar,←map_sub]
    apply congrArg (Hub.psi model.y)
    ring
  rw [k,k,mul_one,mul_one]
  change Seat.G t*(_ * Seat.act s A B-_*Seat.act t A B)=
    (_*Seat.G s-_*Seat.G t)*Seat.act t A B
  linear_combination (Seat.H (zeroRows t)).coeff 0 * h

end D7.RowRec
