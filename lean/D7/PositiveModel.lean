import D7.SeriesOpen
import D7.PositiveTypes

/-! # The actual two positive-branch series in star coordinates -/
noncomputable section
open PowerSeries
namespace D7.Machine
open Trunk Deck
open FD (Regular UnitAt chain linear top conv)

variable {R : Type} [CommRing R]

structure Model (R : Type) [CommRing R] where
  u : R
  y : ℕ → R
  b : ℕ → R
  inv : ∀ i, 0 < i → y i*b i=1

variable (M : Model R)

def index (h : ℕ) := max h 1

def root (i : ℕ) : Open R := Polynomial.C (M.b i)*Polynomial.X^i
def terminal (i : ℕ) := Hub.edgeVar M.u*root M i
def openRow (h : ℕ) := chain (root M (index h)) (terminal M)

def cut (h : ℕ) (c : Row) := read M.y (openRow M h c)
def meet (h : ℕ) (c : Row) := C (Hub.edgeVar M.u)*openRow M h c
def attach (h : ℕ) (c : Row) := meet M h c * FD.inv1 (scalar (cut M h c))

lemma root_value (i : ℕ) (hi : 0 < i) : Hub.psi M.y (root M i)=1 := by
  rw [root,Hub.scalar,Hub.psi,Hub.phi_power _ _ _ hi.ne',mul_comm,M.inv i hi]

lemma cut_unit (h : ℕ) : UnitAt (cut M h) := by
  intro c
  rw [cut,read,FD.lift_const,openRow,FD.chain_const]
  exact root_value M _ (by unfold index; omega)

lemma scalar_unit (h : ℕ) : UnitAt (fun c => scalar (cut M h c)) := by
  intro c
  rw [constant_scalar,cut_unit M h c,map_one]

lemma cut_reg (h : ℕ) : Regular (cut M h) :=
  (FD.reg_chain _ _).transport _

lemma open_reg (h : ℕ) : Regular (openRow M h) := FD.reg_chain _ _

lemma meet_reg (h : ℕ) : Regular (meet M h) :=
  (open_reg M h).scale _

lemma attach_reg (h : ℕ) : Regular (attach M h) :=
  ((cut_reg M h).change Polynomial.C).quot (meet_reg M h) (scalar_unit M h)

lemma attach_eq (h : ℕ) (c : Row) : scalar (cut M h c)*attach M h c=meet M h c := by
  rw [attach,mul_left_comm,FD.mul_inv (scalar_unit M h c),mul_one]

lemma attach_equation (h : ℕ) (L : Row) :
    conv (fun T => Polynomial.C (top (cut M h) T)) (top (attach M h)) L =
      Hub.edgeVar M.u*(root M (index h)*(L.map (terminal M)).prod) := by
  have e := congrFun (FD.top_mul ((cut_reg M h).change Polynomial.C) (attach_reg M h)) L
  change top (fun c => scalar (cut M h c)*attach M h c) L =
    conv (top (fun c => PowerSeries.map Polynomial.C (cut M h c))) (top (attach M h)) L at e
  have t : top (fun c => PowerSeries.map Polynomial.C (cut M h c))=
      (fun T => Polynomial.C (top (cut M h) T)) := funext (FD.top_change _ _)
  rw [t,show (fun c => scalar (cut M h c)*attach M h c)=meet M h from funext (attach_eq M h)] at e
  rw [←e,top]
  unfold meet
  rw [FD.scalar,coeff_C_mul]
  exact congrArg (Hub.edgeVar M.u * ·) (FD.top_chain (root M (index h)) (terminal M) L)

lemma cut_top (h : ℕ) (L : Row) :
    top (cut M h) L=Hub.psi M.y (root M (index h)*(L.map (terminal M)).prod) := by
  unfold cut read openRow
  rw [FD.top_lift,FD.top_chain]
  rfl

def free (A : Bag) := FD.pool A (cut M)
def bound (A : Bag) := FD.openPool A (attach M)
def cumulant (h : ℕ) := top (fun c => FD.D (cut M h c))
def marked (h : ℕ) := top (attach M h)

lemma free_unit (A : Bag) : constantCoeff (free M A)=1 := FD.pool_const (cut_unit M) A
lemma bound_unit (A : Bag) : constantCoeff (bound M A)=1 := FD.open_const _ _

variable [IsDomain R] [CharZero R] {j : ℕ} {A B : Bag}

theorem free_first (e : Below j A B) :
    X^j ∣ free M A-free M B ∧
    (j:R)*coeff j (free M A-free M B)=FD.delta (slice j A) (slice j B) (cumulant M) :=
  FD.cut_transfer (cut_reg M) (cut_unit M) e

theorem bound_first (e : Below j A B) :
    X^(j+1) ∣ bound M A-bound M B ∧
    coeff (j+1) (bound M A-bound M B)=FD.delta (slice j A) (slice j B) (marked M) :=
  FD.join_transfer (attach_reg M) e

end D7.Machine
