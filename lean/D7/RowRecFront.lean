import D7.RowRecSame
import D7.LawIterate

/-!
# First Laurent exponent of a marked layer

Read exponents in increasing index order. The additive projection is
used so that a zero proposed coefficient also records a strict bound.
Only translation by a monomial is needed.
-/

noncomputable section
namespace D7.RowRec
open Pole (atVec basis expo)
open scoped Classical

def Front (p : Pole.Laurent) (v : Pole.Vector) (q : ℚ) : Prop :=
  atVec v p=q ∧ ∀ w : Pole.Vector, toLex w<toLex v → atVec w p=0

lemma lex_lt {v w : Pole.Vector} :
    toLex v<toLex w ↔ ∃ i, (∀ j, j < i → v j=w j) ∧ v i<w i := Iff.rfl

lemma at_shift (v w : Pole.Vector) (p : Pole.Laurent) :
    atVec w (Pole.unit v*p)=atVec (w-v) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of u =>
    change atVec w (Pole.unit v*Pole.unit u)=atVec (w-v) (Pole.unit u)
    rw [Pole.plus,Pole.at_unit,Pole.at_unit,eq_sub_iff_add_eq,add_comm v]
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb]
  | smul r a ha => rw [mul_smul_comm,map_rat_smul,map_rat_smul,ha]

lemma unit_front (v : Pole.Vector) : Front (Pole.unit v) v 1 := by
  refine ⟨by rw [Pole.at_unit,ite_eq_left rfl],?_⟩
  intro w lt
  rw [Pole.at_unit,ite_eq_right (by rintro rfl;exact lt.ne rfl)]

variable {p q : Pole.Laurent} {v w : Pole.Vector} {a b : ℚ}

lemma Front.earlier (h : Front p v a) (lt : toLex w<toLex v) : Front p w 0 :=
  ⟨h.2 _ lt,fun _ e => h.2 _ (e.trans lt)⟩

lemma Front.shift (h : Front p v a) (u : Pole.Vector) :
    Front (Pole.unit u*p) (u+v) a := by
  refine ⟨by rw [at_shift,add_sub_cancel_left,h.1],?_⟩
  intro m lt
  rw [at_shift]
  apply h.2
  rwa [toLex_sub,sub_lt_iff_lt_add,add_comm,←toLex_add]

lemma Front.sub (h : Front p v a) (r : Front q v b) : Front (p-q) v (a-b) := by
  refine ⟨by rw [map_sub,h.1,r.1],?_⟩
  intro m lt
  rw [map_sub,h.2 _ lt,r.2 _ lt,sub_self]

def rootFront (h : ℕ) (L : Row) := -basis h+expo h L L

def firstShift (h d : ℕ) (L : Row) := rootFront h L+basis (h+d)

lemma earlier_raw {h d : ℕ} (hd : 0<d) {L : Row} (hl : Pole.valid L) (ne : L≠0) :
    toLex (firstShift h d L)<toLex (Pole.topExp h d L) := by
  refine lex_lt.mpr ⟨h,?_,?_⟩
  · intro i hi
    simp only [firstShift,rootFront,Pole.topExp,expo,Pole.denom,Pi.add_apply,Pole.shift_count,
      ite_eq_right (not_le.mpr hi),ite_eq_right hi.ne,basis]
    split_ifs <;> omega
  have hp := Multiset.card_pos.mpr ne
  simp only [firstShift,rootFront,Pole.topExp,Pole.denom,Pi.add_apply,Pole.top_root _ _ hl,basis]
  split_ifs <;> omega

lemma earlier_block {h : ℕ} {L : Row} (hl : Pole.valid L) (len : 1<L.card) :
    toLex (expo h L L)<toLex (expo h L {L.sum}) := by
  refine lex_lt.mpr ⟨h,?_,?_⟩
  · intro i hi
    simp only [expo,Pole.shift_count,ite_eq_right (not_le.mpr hi),ite_eq_right hi.ne]
  have hpos := Pole.pos_single hl (by omega)
  rw [Pole.top_root _ _ hl,Pole.top_root _ _ hpos,Multiset.card_singleton]
  omega

def singletonFactor : ℕ → ℚ
  | 0 => 1
  | j+1 => -((j:ℚ)+1)*singletonFactor j

lemma singletonFactor_ne (j : ℕ) : singletonFactor j≠0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih => rw [singletonFactor];exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) ih

end D7.RowRec
