import D7.RowRecFrontRec

/-!
# The actual two-mark response

Unfold the first quotient by its convolution identity and leave the
second intact. The unreduced term then requires only one shifted
response from the second marked layer.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Symbol (Head ask model)
open Pole (basis)

def pairQ (d h g : ℕ) (L M : Row) := ask d (Symbol.B h L*Symbol.B g M)
def pairR (d h g : ℕ) (L M : Row) := (pairQ d h g L M).coeff (L.card+M.card)

def partialQ (d h g : ℕ) (L M : Row) :=
  ask d (Machine.root model h * (L.map (Machine.terminal model)).prod * Symbol.B g M)

def partialR (d h g : ℕ) (L M : Row) :=
  Pole.b h*(L.map Pole.b).prod * Symbol.R (d+h+L.sum) g M

lemma pair_convolution (d h g : ℕ) (hp : 0<h) (M L : Row) :
    FD.conv (Symbol.A h) (fun T => pairQ d h g T M) L=partialQ d h g L M := by
  rw [partialQ,←Symbol.unmark_top h hp,FD.conv,FD.conv,ask,←Multiset.sum_map_mul_right,
    ←Multiset.sum_map_mul_left,map_multiset_sum,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p _
  rw [Function.comp_apply,pairQ,ask,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  ring

lemma partial_empty (d h g : ℕ) (M : Row) :
    partialQ d h g 0 M=C (Pole.b h)*Symbol.responseQ g (d+h) M := by
  rw [partialQ,ask,Multiset.map_zero,Multiset.prod_zero,mul_one,Machine.root,
    Symbol.responseQ,ask,←Hub.scalar,pow_add]
  apply congrArg (Hub.psi model.y)
  change X^d*(C (C (Pole.b h))*X^h*Symbol.B g M)=_
  ring

lemma partial_step (d h g i : ℕ) (L M : Row) :
    partialQ d h g (i ::ₘ L) M=
      C (Pole.b i)*(partialQ (d+i+1) h g L M + X*partialQ (d+i) h g L M) := by
  unfold partialQ ask
  rw [Multiset.map_cons,Multiset.prod_cons]
  have t : Machine.terminal model i=(X+C X)*(C (C (Pole.b i))*X^i) := by
    simp [Machine.terminal,Machine.root,Hub.edgeVar,model]
  rw [t,←Hub.scalar (Hub.psi model.y) X,←map_add,←Hub.scalar]
  apply congrArg (Hub.psi model.y)
  rw [pow_succ,pow_add]
  ring

lemma partial_head (d h g : ℕ) (gp : 0<g) (L M : Row) :
    Head (partialQ d h g L M) (L.card+M.card) (partialR d h g L M) := by
  induction L using Multiset.induction_on generalizing d with
  | empty =>
    rw [partial_empty,partialR,Multiset.map_zero,Multiset.prod_zero,mul_one,Multiset.sum_zero,
      Nat.add_zero,Multiset.card_zero,zero_add]
    exact (Symbol.quotient_head _ gp _ _).scale _
  | cons i L ih =>
    have e := ((ih (d+i+1)).next.add (ih (d+i)).shift).scale (Pole.b i)
    rw [partial_step,partialR,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,
      Multiset.sum_cons,show L.card+1+M.card=L.card+M.card+1 by omega,
      show d+h+(i+L.sum)=d+i+h+L.sum by omega]
    convert e using 1
    unfold partialR
    ring

lemma pair_recurrence (d h g : ℕ) (hp : 0<h) (gp : 0<g) (L M : Row) :
    Head (pairQ d h g L M) (L.card+M.card) (pairR d h g L M) ∧
    pairR d h g L M=partialR d h g L M -
      ((Pole.only L).map fun p => Pole.block h p.1 * pairR d h g p.2 M).sum := by
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    have z := Symbol.invert (Symbol.A h) (fun T => pairQ d h g T M)
      (fun T => partialQ d h g T M) (Symbol.cut_zero h) (pair_convolution d h g hp M) L
    have x := Symbol.head_sum (L.card+M.card) (S:=Pole.only L)
      (f:=fun p => Symbol.A h p.1*pairQ d h g p.2 M)
      (g:=fun p => Pole.block h p.1*pairR d h g p.2 M) (fun p a => by
        obtain ⟨b,ne⟩ := Multiset.mem_filter.mp a
        have ht : p.2<L := by
          rw [←Multiset.mem_antidiagonal.mp b]
          exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr ne)
        rw [←FD.split_size b,Nat.add_assoc]
        exact (Symbol.cut_head h hp _).mul (ih _ ht).1)
    have e := (partial_head d h g gp L M).sub x
    rw [←z] at e
    exact ⟨⟨e.1,rfl⟩,e.2⟩

def jointFront (h g : ℕ) (L M : Row) := firstShift h g L+rootFront g M

lemma partial_front {h g : ℕ} (hp : 0<h) (gp : 0<g) {M : Row} (v : Pole.valid M) (L : Row) :
    Front (partialR 0 h g L M) (Pole.topExp h g L+rootFront g M) (singletonFactor M.card) := by
  rw [partialR,zero_add,Pole.denom_prod,Pole.b,Pole.plus]
  have q := (shift_front (h:=g) (d:=h+L.sum) (by omega) (by omega) v).shift
    (-basis h+Pole.denom L)
  convert q using 1
  rw [Pole.topExp,firstShift,add_comm (h+L.sum) g]
  abel

lemma pair_front {h g : ℕ} (hp : 0<h) (gp : 0<g) {L M : Row}
    (u : Pole.valid L) (v : Pole.valid M) :
    Front (pairR 0 h g L M) (jointFront h g L M) (singletonFactor L.card*singletonFactor M.card) := by
  have initial : Front (partialR 0 h g 0 M) (firstShift h g 0+rootFront g M) (singletonFactor M.card) := by
    have e := partial_front hp gp v 0
    rwa [Pole.topExp,Multiset.sum_zero,Nat.add_zero,
      show Pole.denom 0=Pole.expo h 0 0 by funext i;simp [Pole.denom,Pole.expo]] at e
  have later (T : Row) (a : Pole.valid T) (b : T≠0) :
      Front (partialR 0 h g T M) (firstShift h g T+rootFront g M) 0 := by
    apply (partial_front hp gp v T).earlier
    rw [toLex_add,toLex_add,add_lt_add_iff_right]
    exact earlier_raw gp a b
  exact mark_recursion (fun L => pairR 0 h g L M) (fun L => partialR 0 h g L M)
    (fun T => (pair_recurrence _ _ _ hp gp T M).2) initial later u

end D7.RowRec
