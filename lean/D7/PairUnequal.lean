import D7.MarkResponse

/-! # The exceptional order-zero term for unequal numbers of neighbours -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {A B : Bag} {j n m : ℕ} {p : Poly} {w : Laurent}

lemma remove_y (A B : Bag) (i : ℕ) : normShift i A B*C (y i)=markShift i A B := by
  rw [normShift,mul_comm _ (C (y i)),←mul_assoc,←map_mul,yb,map_one,one_mul]

lemma cancel_empty (e : p*C (y 1)=shifted 1 A B*
    ((n:Poly)*X+C w-(m:Poly)*X)) :
    (p+(m:Poly)*normShift 1 A B-(n:Poly)*normShift 1 A B)*C (y 1)=
      C w*shifted 1 A B+(m:Poly)*shifted 2 A B-(n:Poly)*shifted 2 A B := by
  rw [sub_mul,add_mul,e,mul_assoc (m:Poly),mul_assoc (n:Poly),
    remove_y,shift_response]
  ring

lemma transfer_lower (x : Line (j+1) p) (hj : 0<j) {q : Poly} {i : ℕ}
    (e : p*C (y i)=q) (lo : q.natDegree≤j) : q=0 := by
  have r := coeff_eq_zero_of_natDegree_lt (p:=q) (n:=j+1) (by omega)
  rw [←e,coeff_mul_C] at r
  have t := x.unique (by omega) ((mul_eq_zero.mp r).resolve_right (y_ne _))
  rw [←e,t,zero_mul]

theorem unequal_empty (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (x : Line (j+1) p) (a : Line (j+1) (normShift 1 A B)) (lin : Linear w)
    (e : p*C (y 1)=shifted 1 A B*((n:Poly)*X+C w-(m:Poly)*X)) :
    m=n := by
  have t := cancel_empty e
  have b := shifted_head u v 2
  have r := (((shifted_head u v 1).scale w).add (nat_head b m)).sub (nat_head b n)
  have z := transfer_lower ((x.add (a.nat m)).sub (a.nat n)) hj t r.1
  have f := r.2
  rw [z,coeff_zero] at f
  have q : w*FD.delta A B (R 1)+((m:ℚ)-n) • FD.delta A B (R 2)=0 := by
    rw [sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
      nsmul_eq_mul,nsmul_eq_mul,←add_sub_assoc]
    exact f.symm
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp (two_shifts u v hj ne lin q).1)

end D7.Seat
