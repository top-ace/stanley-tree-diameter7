import D7.RowRecOpen

/-!
# Clearing the common scale in the first correction

The positive moments y_i for i≥2 are d times the auxiliary moments w_i.
A single scaled terminal carries b_i=d/y_i. In the double selection the
open polynomial is divisible by X², so closing it removes one factor d.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

structure Frame (R : Type) [CommRing R] where
  d : R
  u : R
  x : ℕ → R
  y : ℕ → R
  b : ℕ → R
  w : ℕ → R

variable {R : Type} [CommRing R]

def term (F : Frame R) (i : ℕ) := Hub.edgeVar F.u*(C (F.b i)*X^i)

def pairWeight (F : Frame R) (c : Row) := Hub.psi F.w (twoPick (term F) c)

def revised (F : Frame R) (c : Row) : R[X] :=
  C (pairWeight F c)+Hub.edgeVar F.u*form (term F) c

def firstOpen (F : Frame R) (W : Side) (D : Row) :=
  full F.x W*form (term F) D + replaceOne (headFactor F.x) (revised F) W

def firstClosed (F : Frame R) (W : Side) (D : Row) :=
  Hub.psi F.y (firstOpen F W D) + F.d*F.u*Polynomial.constantCoeff (full F.x W)

def whole (F : Frame R) (A B : Side) (L K : Row) :=
  firstClosed F A L*Hub.psi F.y (full F.x B) +
  Hub.psi F.y (full F.x A)*firstClosed F B K +
  F.d*Hub.psi F.y (Hub.edgeVar F.u*full F.x A*full F.x B)

structure Realizes (M : Machine.Model R) (F : Frame R) : Prop where
  nonzero : F.d≠0
  sameU : F.u=M.u
  sameX : F.x=coord M
  sameY : F.y=M.y
  scaled : ∀ i, F.b i=F.d*M.b i
  high : ∀ i, 2 ≤ i → M.y i=F.d*F.w i

lemma form_scalar {R : Type} [CommRing R] (a : R) (x : ℕ → R) (c : Row) :
    form (fun i => a*x i) c=a*form x c := Multiset.sum_map_mul_left

lemma twoPick_scalar (a : R) (x : ℕ → R) (c : Row) :
    twoPick (fun i => a*x i) c=a^2*twoPick x c := by
  induction c using Multiset.induction_on with
  | empty => simp [pick_empty]
  | cons i c ih =>
    rw [pick_cons,pick_cons,form_scalar,ih]
    ring

lemma replace_scalar (a : R) (f g : Row → R) (W : Side) :
    replaceOne f (fun c => a*g c) W=a*replaceOne f g W := by
  induction W using Multiset.induction_on with
  | empty => simp [replace_empty]
  | cons c W ih =>
    rw [replace_cons,replace_cons,ih]
    ring

lemma term_dvd (M : Machine.Model R) (i : ℕ) (hi : 0 < i) :
    X ∣ Machine.terminal M i :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self X hi.ne') _) _

lemma form_dvd (M : Machine.Model R) (c : Row) (hc : ∀ i∈c, 0 < i) :
    X ∣ form (Machine.terminal M) c := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form]
    exact dvd_add (term_dvd M i (hc i (Multiset.mem_cons_self ..)))
      (ih (fun n hn => hc n (Multiset.mem_cons_of_mem hn)))

lemma pick_dvd (M : Machine.Model R) (c : Row) (hc : ∀ i∈c, 0 < i) :
    X^2 ∣ twoPick (Machine.terminal M) c := by
  induction c using Multiset.induction_on with
  | empty => rw [pick_empty]; exact dvd_zero _
  | cons i c ih =>
    have h : ∀ j∈c, 0 < j := fun j hj => hc j (Multiset.mem_cons_of_mem hj)
    have hd := form_dvd M c h
    rw [pick_cons]
    apply dvd_add (ih h)
    rw [sq]
    exact mul_dvd_mul (term_dvd M i (hc i (Multiset.mem_cons_self ..))) hd

variable {M : Machine.Model R} {F : Frame R}

lemma Realizes.psi_high (h : Realizes M F) (P : R[X]) (hp : X^2 ∣ P) :
    Hub.psi M.y P=F.d*Hub.psi F.w P := by
  obtain ⟨Q,rfl⟩ := hp
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_left_comm,←pow_add,Hub.scalar,Hub.scalar,
      Hub.psi,Hub.psi,Hub.phi_power _ _ _ (by omega),Hub.phi_power _ _ _ (by omega),
      h.high _ (by omega)]
    ring

lemma Realizes.term_eq (h : Realizes M F) :
    term F=(fun i => C F.d*Machine.terminal M i) := by
  funext i
  rw [term,h.sameU,h.scaled,map_mul,Machine.terminal,Machine.root]
  ring

lemma Realizes.revised_eq (h : Realizes M F) (c : Row)
    (hc : ∀ i∈c, 0 < i) : revised F c=C F.d*bumpRow M c := by
  have e : pairWeight F c=F.d*Hub.psi M.y (twoPick (Machine.terminal M) c) := by
    rw [pairWeight,h.term_eq,twoPick_scalar,←map_pow,Hub.scalar,
      h.psi_high _ (pick_dvd M c hc)]
    ring
  rw [revised,e,h.term_eq,form_scalar,h.sameU,bumpRow,map_mul]
  ring

lemma Realizes.replaced (h : Realizes M F) (W : Side) (hw : valid W) :
    replaceOne (headFactor F.x) (revised F) W=
      C F.d*replaceOne (headFactor (coord M)) (bumpRow M) W := by
  rw [←replace_scalar,h.sameX,replaceOne,replaceOne]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [h.revised_eq c (hw c hc)]

end D7.RowRec
