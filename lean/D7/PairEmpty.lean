import D7.PairCommon
import D7.PoleCross

/-! # The zero-order test at an empty zero centre -/
noncomputable section
open Polynomial
namespace D7.Seat
open Trunk Symbol Deck Pole

def display (L : Row) := (L.map z).sum

lemma display_linear (L : Row) : Linear (display L) := by
  induction L using Multiset.induction_on with
  | empty => simpa [display] using Linear.zero
  | cons i L ih =>
    rw [display,Multiset.map_cons,Multiset.sum_cons]
    exact (linear_z i).add ih

lemma jump_inj : Function.Injective jump := by
  intro i k e
  by_contra m
  have u := congrFun e i
  rw [jump_at,jump,Pi.sub_apply,basis,basis,ite_eq_right m] at u
  split at u <;> omega

lemma display_count (L : Row) (i : ℕ) :
    atVec (jump i) (display L)=L.count i := by
  induction L using Multiset.induction_on with
  | empty => simp [display]
  | cons k L ih =>
    change atVec _ (L.map z).sum=_ at ih
    rw [display,Multiset.map_cons,Multiset.sum_cons,map_add,ih,z,at_unit,
      jump_inj.eq_iff,Multiset.count_cons,Nat.cast_add]
    split_ifs <;> simp [add_comm] <;> omega

lemma display_inj : Function.Injective display := by
  intro L M e
  apply Multiset.ext.mpr
  intro i
  exact Nat.cast_injective (R:=ℚ) ((display_count L i).symm.trans
    ((congrArg (atVec (jump i)) e).trans (display_count M i)))

lemma form_eq (L : Row) : form L=(L.card:Poly)*X+C (display L) := by
  induction L using Multiset.induction_on with
  | empty => simp [form,RowRec.form,display]
  | cons i L ih =>
    have eq : form (i ::ₘ L)=X+C (z i)+form L := by
      simp [form,RowRec.form,RowRec.coord,model,z_eq,add_comm]
    rw [eq,ih,Multiset.card_cons,Nat.cast_succ,display,display,Multiset.map_cons,
      Multiset.sum_cons,map_add]
    ring

variable {s u : Side} {j : ℕ}

lemma impact_empty (h : Isolated s) (j : ℕ) (u : Side) :
    impact j s u=Hub.psi model.y (change j s u) := by
  rw [impact,start_isolated h,one_mul]

lemma impact_zero (h : Isolated s) (a : Seat.Fixed s u) :
    impact 0 s u=form (RowRec.buds s)-form (RowRec.buds u) := by
  have g := (closed (j:=0) a (fun _ m => (Nat.not_lt_zero _ m).elim)).leading
  have u0 : Isolated u := ⟨a.1.symm.trans h.1,a.2.symm.trans h.2⟩
  rw [zero_add,map_sub,linear_iso h,linear_iso u0,add_sub_add_right_eq_sub] at g
  exact g.symm

lemma buds_zero (s : Side) :
    slice 0 (bright s)=(RowRec.buds s).map (fun i => (i,(0:Row))) := by
  rw [slice_zero,RowRec.buds,Multiset.map_map];rfl

lemma impact_ne (h : Isolated s) (a : Seat.Fixed s u) (e : First j (bright s) (bright u)) :
    impact j s u≠0 := by
  intro eq
  by_cases p : j=0
  · subst j
    rw [impact_zero h a,form_eq,form_eq] at eq
    have z := congrArg constantCoeff (sub_eq_zero.mp eq)
    simp at z
    apply e.2
    rw [buds_zero,buds_zero,display_inj z]
  have k := Nat.pos_of_ne_zero p
  have g := (change_head s u k).2
  rw [←impact_empty h,eq,coeff_zero] at g
  exact selected_ne (allowed s) (allowed u) e k (by decide : 0<1) g.symm

end D7.Seat
