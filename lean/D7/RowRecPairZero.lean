import D7.RowRecPairNon

/-!
# The correction at a second layer of length zero

The extra term is the pairing with a single marked root of label one.
Realize its removal by adding copies of that root to the opposite
multisets. Equality of the enlarged multisets would imply equality of
the original cardinalities and then of the original multisets.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (Tag)
open Deck (Bag)
open Pole (Layer)
open Symbol (model)

variable {A B U V : Bag} {j l : ℕ}

lemma quotient_empty {h : ℕ} (hp : 0<h) : Symbol.B h 0=Machine.root model h := by
  simpa [FD.conv,Symbol.cut_zero] using Symbol.unmark_top h hp 0

lemma unshifted_empty {h : ℕ} (hp : 0<h) : Symbol.R 0 h 0=1 := by
  rw [Symbol.R,Symbol.responseQ,quotient_empty hp,Symbol.ask,pow_zero,one_mul,Machine.root,
    Hub.scalar,Hub.psi,Hub.phi_power _ _ _ hp.ne']
  simp [model,←map_mul,mul_comm (Pole.b h),Pole.yb]

lemma unshifted_total (l : Layer 0 U) : FD.total U (Symbol.R 0)=(U.card:Pole.Laurent) := by
  have e : U.map (fun a => Symbol.R 0 a.1 a.2)=U.map (fun _ => 1) := by
    apply Multiset.map_congr rfl
    intro a ha
    rw [Multiset.card_eq_zero.mp (l a ha).2.2,unshifted_empty (l a ha).1]
  rw [FD.total,e,Multiset.map_const',Multiset.sum_replicate,nsmul_one]

lemma unshifted_positive (l : Layer j U) (pos : 0<j) : FD.total U (Symbol.R 0)=0 := by
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
  have hn := Multiset.card_pos.mp (pos.trans_eq (l a ha).2.2.symm)
  rw [Symbol.R,Symbol.responseQ_zero _ hn,coeff_zero]

def rootOne : Tag := (1,0)

lemma pair_one (a : Tag) : pairEntry a rootOne=Pole.b 1*Symbol.R 1 a.1 a.2 := by
  have h : pairQ 0 a.1 1 a.2 0=C (Pole.b 1)*Symbol.responseQ a.1 1 a.2 := by
    rw [pairQ,quotient_empty (by decide),Machine.root,Symbol.responseQ,Symbol.ask,
      Symbol.ask,pow_zero,one_mul,←Hub.scalar]
    apply congrArg (Hub.psi model.y)
    change Symbol.B a.1 a.2 * (C (C (Pole.b 1))*X^1)=_
    ring
  rw [pairEntry,rootOne,pairR]
  change (pairQ 0 a.1 1 a.2 0).coeff (a.2.card+Multiset.card (0:Row))=_
  rw [h,Multiset.card_zero,add_zero,coeff_C_mul,Symbol.R]

def paddedLayer (m p : ℕ) (U V : Bag) := m • U + ((p+m)*V.card) • ({rootOne}:Bag)

lemma padded_regular (m p : ℕ) (U V : Bag) (h : Layer 0 U) :
    Layer 0 (paddedLayer m p U V) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with left|right
  · exact h a (Multiset.mem_nsmul.mp left).2
  rw [Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp right).2]
  simp [Pole.Regular,rootOne,Pole.valid]

lemma padded_injective {m p : ℕ} (hm : 0<m) (hp : 0<p)
    (eq : paddedLayer m p U V=paddedLayer m p V U) : U=V := by
  have e := congrArg Multiset.card eq
  simp only [paddedLayer,Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,
    mul_one,add_mul] at e
  have c : U.card=V.card := by
    apply Nat.eq_of_mul_eq_mul_left hp
    omega
  rw [paddedLayer,paddedLayer,c] at eq
  have k := add_right_cancel eq
  apply Multiset.ext.mpr
  intro a
  have t := congrArg (Multiset.count a) k
  rw [Multiset.count_nsmul,Multiset.count_nsmul] at t
  exact Nat.eq_of_mul_eq_mul_left hm t

lemma padded_value (m p : ℕ) (U V : Bag) (a : Tag) :
    tagDiff (paddedLayer m p U V) (paddedLayer m p V U) (pairEntry a)=
      m*tagDiff U V (pairEntry a) -
      (p+m:Pole.Laurent)*(U.card-V.card:Pole.Laurent)*Pole.b 1*Symbol.R 1 a.1 a.2 := by
  simp only [tagDiff,paddedLayer,Multiset.map_add,Multiset.map_nsmul,Multiset.sum_add,
    Multiset.sum_nsmul,Multiset.map_singleton,Multiset.sum_singleton,pair_one,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add]
  ring

lemma padded_sum (m p : ℕ) (u : Layer 0 U) (v : Layer 0 V) :
    twoMarks A B (paddedLayer m p U V) (paddedLayer m p V U)=
      m*twoMarks A B U V -
      (p+m:Pole.Laurent)*Seat.responseAt U V 0*Pole.b 1*Seat.responseAt A B 1 := by
  rw [Seat.responseAt,FD.delta,unshifted_total u,unshifted_total v]
  simp only [twoMarks,padded_value]
  simp only [tagDiff,Multiset.sum_map_sub,Multiset.sum_map_mul_left,
    Seat.responseAt,FD.delta,FD.total]
  ring

end D7.RowRec
