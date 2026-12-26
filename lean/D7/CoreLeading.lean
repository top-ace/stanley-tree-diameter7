import D7.ScaleOrder

/-! # The unperturbed core and its two closure orders -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Pole Machine

def form (c : Row) := RowRec.form (RowRec.coord model) c
def H (A : RowRec.Side) := RowRec.full (RowRec.coord model) A
def weight (A : RowRec.Side) := (RowRec.profile A).prod
def start (s : Side) := PowerSeries.constantCoeff (core model s)
def G (s : Side) := Hub.psi model.y (start s)
def E (s : Side) := ask 1 (start s)
def Ready (s : Side) := leaves s≠0 ∨ zeroRows s≠0
def Isolated (s : Side) := leaves s=0 ∧ zeroRows s=0

lemma start_eq (s : Side) : start s=C (Hub.rate model.b (leaves s))*X^(leaves s)*H (zeroRows s) := by
  change PowerSeries.constantCoeff (Machine.scalar (PowerSeries.C (Hub.rate model.b (leaves s))) *
    PowerSeries.C X^(leaves s) * RowRec.armProduct model (zeroRows s))=_
  rw [map_mul,map_mul,constant_scalar,map_pow,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_C,
    RowRec.arm_start _ _ (RowRec.valid_rows s)]
  rfl

lemma start_zero {s : Side} (h : leaves s=0) : start s=H (zeroRows s) := by
  simp [start_eq,h,Hub.rate]

lemma start_isolated {s : Side} (h : Isolated s) : start s=1 := by
  rw [start_zero h.1,h.2];simp [H,RowRec.full,RowRec.product]

lemma H_empty : H 0=1 := by simp [H,RowRec.full,RowRec.product]
lemma H_add (c : Row) (A : RowRec.Side) : H (c ::ₘ A)=(X+C (form c))*H A := by
  rw [H,H,RowRec.full,RowRec.full,Multiset.map_cons,RowRec.product_cons]
  rfl

lemma weight_add (c : Row) (A : RowRec.Side) : weight (c ::ₘ A)=c.card*weight A := by
  simp [weight,RowRec.profile]

def Positive (A : RowRec.Side) := ∀ c∈A, 0<c.card

lemma weight_pos {A : RowRec.Side} (h : Positive A) : 0<weight A := by
  induction A using Multiset.induction_on with
  | empty => simp [weight,RowRec.profile]
  | cons c A ih =>
    rw [weight_add]
    exact Nat.mul_pos (h c (Multiset.mem_cons_self ..)) (ih (fun _ a => h _ (Multiset.mem_cons_of_mem a)))

lemma positive (s : Side) : Positive (zeroRows s) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hb).1).2

lemma coord_head (i : ℕ) : Head (RowRec.coord model i) 1 1 := by
  have k : RowRec.coord model i=X+C (y (i+1)*b i) := by
    simp [RowRec.coord,model,add_comm]
  rw [k]
  exact ⟨(natDegree_X_add_C _).le,by simp⟩

lemma form_head (c : Row) : Head (form c) 1 c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [form,RowRec.form,Head]
  | cons i c ih =>
    have z := (coord_head i).add ih
    simpa [form,RowRec.form,add_comm] using z

lemma ask_empty (d : ℕ) (hd : 0<d) : ask d (H 0)=C (y d) := by
  rw [ask,H_empty,mul_one,Hub.psi,Hub.phi_power _ _ _ hd.ne'];rfl

lemma ask_step (d : ℕ) (c : Row) (A : RowRec.Side) :
    ask d (H (c ::ₘ A))=ask (d+1) (H A)+form c*ask d (H A) := by
  rw [ask,H_add,ask,ask,←Hub.scalar,←map_add,pow_succ]
  apply congrArg (Hub.psi model.y)
  ring

lemma ask_head (A : RowRec.Side) (d : ℕ) (hd : 0<d) :
    Head (ask d (H A)) A.card (weight A*y d) := by
  induction A using Multiset.induction_on generalizing d with
  | empty =>
    rw [ask_empty d hd]
    simpa [weight,RowRec.profile] using head_C (y d)
  | cons c A ih =>
    have e := (form_head c).mul (ih d hd)
    rw [add_comm 1] at e
    rw [ask_step,Multiset.card_cons,weight_add,Nat.cast_mul,mul_assoc]
    simpa only [zero_add] using (ih (d+1) (by omega)).next.add e

lemma zero_head {A : RowRec.Side} (h : Positive A) (ne : A≠0) :
    ∃ a : ℕ, 0<a ∧ Head (ask 0 (H A)) (A.card-1) (a*y 1) := by
  induction A using Multiset.induction_on with
  | empty => exact (ne rfl).elim
  | cons c A ih =>
    have pos : Positive A := fun _ e => h _ (Multiset.mem_cons_of_mem e)
    have w := weight_pos pos
    rw [ask_step,Multiset.card_cons,Nat.add_sub_cancel]
    by_cases a : A=0
    · subst A
      have z : ask 0 (H 0)=0 := by simp [ask,H_empty,Hub.psi,Hub.phi_one]
      rw [z,mul_zero,add_zero]
      exact ⟨_,w,ask_head _ 1 (by decide)⟩
    obtain ⟨n,hp,k⟩ := ih pos a
    have b := (form_head c).mul k
    rw [show 1+(A.card-1)=A.card by have := Multiset.card_pos.mpr a;omega] at b
    refine ⟨weight A+c.card*n,by omega,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact (ask_head A 1 (by decide)).add b

end D7.Seat
