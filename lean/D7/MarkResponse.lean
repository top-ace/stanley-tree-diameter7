import D7.MarkExtend

/-! # The two scalar responses and the exact marked shift -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def shifted (i : ℕ) (A B : Bag) := FD.delta A B (fun h => responseQ h i)

variable {A B : Bag} {s t u v : Side} {j i : ℕ}

lemma total_response (i : ℕ) (A : Bag) :
    FD.total A (fun h => responseD h i)=
      FD.total A (fun h => responseQ h (i+1))+X*FD.total A (fun h => responseQ h i) := by
  induction A using Multiset.induction_on with
  | empty => simp [FD.total]
  | cons a A ih =>
    rw [FD.total_cons,FD.total_cons,FD.total_cons,responseD_eq,ih,mul_add]
    abel

lemma shift_response (i : ℕ) (A B : Bag) :
    markShift i A B=shifted (i+1) A B+X*shifted i A B := by
  rw [markShift,FD.delta,total_response,total_response,shifted,shifted,FD.delta,FD.delta,
    mul_sub,add_sub_add_comm]

lemma shifted_head (u : Layer j A) (v : Layer j B) (i : ℕ) :
    Head (shifted i A B) j (FD.delta A B (R i)) := by
  have t (W : Bag) (w : Layer j W) :
      Head (FD.total W (fun h => responseQ h i)) j (FD.total W (R i)) := by
    apply head_sum
    intro a ha
    rw [←(w a ha).2.2]
    exact quotient_head _ (w a ha).1 _ _
  exact (t _ u).sub (t _ v)

lemma norm_head (u : Layer j A) (v : Layer j B) (i : ℕ) :
    Head (normShift i A B) (j+1) (b i*FD.delta A B (R i)) := by
  have g := (shifted_head u v (i+1)).next.add (shifted_head u v i).shift
  rw [zero_add,←shift_response] at g
  exact g.scale _

lemma ask_total (i : ℕ) (A : Bag) :
    ask i (FD.total A (Machine.marked model))=FD.total A (fun h => responseD h i) := by
  rw [ask,FD.total,sum_multiply,map_multiset_sum,Multiset.map_map];rfl

lemma ask_sub (i : ℕ) (p q : Dual) : ask i (p-q)=ask i p-ask i q := by
  rw [ask,ask,ask,←map_sub]
  apply congrArg (Hub.psi model.y)
  ring

lemma ask_change (j i : ℕ) (s u : Side) :
    ask i (change j s u)=markShift i (slice j (bright s)) (slice j (bright u)) := by
  rw [change,FD.delta,ask_sub,ask_total,ask_total];rfl

lemma no_zero_shift (hj : 0<j) (u : Layer j A) (v : Layer j B) :
    markShift 0 A B=shifted 1 A B := by
  have t (W : Bag) (w : Layer j W) :
      FD.total W (fun h => responseQ h 0)=0 := by
    rw [FD.total,Multiset.sum_eq_zero]
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hp
    exact responseQ_zero _ (Multiset.card_pos.mp (hj.trans_eq (w a ha).2.2.symm))
  have r : shifted 0 A B=0 := by rw [shifted,FD.delta,t A u,t B v,sub_self]
  rw [shift_response,r,mul_zero,add_zero]

lemma empty_shift (h : Isolated s) (hj : 0<j) (u : Side) :
    impact j s u=shifted 1 (slice j (bright s)) (slice j (bright u)) := by
  rw [impact_empty h,←ask_zero,ask_change,no_zero_shift hj
    (slice_layer (allowed s) j) (slice_layer (allowed u) j)]

lemma free_line (d : Below j (all s t) (all u v)) (hj : 0<j)
    (g : Good (all s t) (all u v)) : Line j (coeffFree j s t u v) := by
  let _ := Pole.char0
  refine ⟨j,hj,_,_,slice_layer (allowed_add (allowed s) (allowed t)) j,
    slice_layer (allowed_add (allowed u) (allowed v)) j,selected_incidence g hj,?_⟩
  rw [nsmul_eq_mul]
  exact (Machine.free_first model d).2

end D7.Seat
