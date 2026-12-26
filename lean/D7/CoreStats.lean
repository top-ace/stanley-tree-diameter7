import D7.PairRecover

/-! # First two coefficients from a multiset of positive row sizes -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Pole

structure Stats where
  P : ℕ
  A : ℕ
  D : ℕ
  B : Laurent
  F : Laurent

def step (c : Row) (u : Stats) : Stats where
  P := c.card*u.P
  A := u.P+c.card*u.A
  D := u.A+c.card*u.D
  B := c.card*u.B+display c*u.P
  F := u.B+c.card*u.F+display c*u.A

inductive Data : RowRec.Side → Stats → Prop where
  | nil : Data 0 ⟨1,0,0,0,0⟩
  | cons {W : RowRec.Side} {u : Stats} (c : Row) (d : Data W u) : Data (c ::ₘ W) (step c u)

lemma data_exists (W : RowRec.Side) : ∃ u, Data W u := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨_,Data.nil⟩
  | cons c W ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨_,h.cons c⟩

variable {W : RowRec.Side} {u : Stats}

lemma Data.prod (d : Data W u) : u.P=weight W := by
  induction d with
  | nil => simp [weight,RowRec.profile]
  | cons c _ ih => rw [step,weight_add];exact congrArg (c.card*·) ih

lemma Data.p_pos (d : Data W u) (v : Positive W) : 0<u.P := by rw [d.prod];exact weight_pos v

lemma Data.a_pos (d : Data W u) (v : Positive W) (ne : W≠0) : 0<u.A := by
  cases d with
  | nil => contradiction
  | cons c g =>
    exact Nat.add_pos_left (g.p_pos (fun _ m => v _ (Multiset.mem_cons_of_mem m))) _

lemma Data.ratio (d : Data W u) (v : Positive W) :
    (u.A:ℚ)=u.P*RowRec.weight (RowRec.profile W) := by
  induction d with
  | nil => simp [RowRec.profile,RowRec.weight]
  | @cons W u c d ih =>
    have n : (c.card:ℚ)≠0 := Nat.cast_ne_zero.mpr (v c (Multiset.mem_cons_self ..)).ne'
    have q := ih (fun _ m => v _ (Multiset.mem_cons_of_mem m))
    simp only [step,Nat.cast_add,Nat.cast_mul,q,RowRec.profile,RowRec.weight,Multiset.map_cons,
      Multiset.sum_cons,RowRec.reciprocal]
    field_simp

def atOne := observe (fun _ => 1)
lemma at_z (i : ℕ) : atOne (z i)=1 := see _ _

lemma at_display (c : Row) : atOne (display c)=c.card := by
  induction c using Multiset.induction_on with
  | empty => simp [display]
  | cons i c ih =>
    rw [display,Multiset.map_cons,Multiset.sum_cons,map_add,at_z,←display,ih,Multiset.card_cons,
      Nat.cast_succ,add_comm]

lemma at_nat (n : ℕ) (w : Laurent) : atOne (n*w)=(n:ℚ)*atOne w := by
  rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

lemma Data.eval (d : Data W u) : atOne u.B=W.card*(u.P:ℚ) ∧ atOne u.F=(W.card-1:ℚ)*u.A := by
  induction d with
  | nil => simp
  | @cons W u c _ ih =>
    simp only [step,map_add,at_nat,mul_comm (display c),at_display,ih.1,ih.2,
      Multiset.card_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
    constructor <;> ring

lemma nat_linear {w : Laurent} (h : Linear w) (n : ℕ) : Linear (n*w) := by
  have e := h.scale (n:ℚ)
  rwa [Nat.cast_smul_eq_nsmul,nsmul_eq_mul] at e

lemma Data.linear (d : Data W u) : Linear u.B ∧ Linear u.F := by
  induction d with
  | nil => exact ⟨Linear.zero,Linear.zero⟩
  | @cons W u c _ ih =>
    simp only [step,mul_comm (display c)]
    exact ⟨(nat_linear ih.1 _).add (nat_linear (display_linear c) _),
      (ih.1.add (nat_linear ih.2 _)).add (nat_linear (display_linear c) _)⟩

end D7.Seat
