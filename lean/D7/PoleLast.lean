import D7.PoleHighest

/-! # The one-block contribution at the last occupied variable -/
noncomputable section
open scoped Classical
namespace D7.Pole
open Trunk Deck

def denom (L : Row) : Vector := fun i => -(L.count i:ℤ)
def topExp (h d : ℕ) (L : Row) : Vector := -basis h+denom L+basis (h+L.sum+d)

lemma denom_prod (L : Row) : (L.map b).prod=unit (denom L) := by
  induction L using Multiset.induction_on with
  | empty => rw [show denom 0=0 by funext i; simp [denom],unit_zero];simp
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,b,plus]
    apply congrArg unit
    funext k
    simp [basis,denom,Multiset.count_cons]

lemma top_unit (h d : ℕ) (L : Row) : full h d L=unit (topExp h d L) := by
  rw [full,denom_prod,b,y,plus,plus,topExp]

lemma top_inj (h d : ℕ) {A B : Row} (e : A.sum=B.sum)
    (eq : topExp h d A=topExp h d B) : A=B := by
  rw [topExp,topExp,e] at eq
  have z := add_left_cancel (add_right_cancel eq)
  apply Multiset.ext.mpr
  intro i
  have r := congrFun z i
  rw [denom,denom] at r
  omega

variable {j h d t N : ℕ} {A B : Bag}

lemma high_count (h d : ℕ) (c : Row) (A : Bag) :
    atVec (topExp h d c) (FD.total A (highPart h d c.sum))=A.count (h,c) := by
  rw [FD.total,map_multiset_sum,Multiset.map_map]
  refine Eq.trans ?_ ((sum_at A (h,c) 1).trans (mul_one _))
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  rintro ⟨r,L⟩ _
  simp only [Function.comp_apply,highPart]
  by_cases x : (r,L)=(h,c)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
    simp [top_unit,at_unit]
  rw [ite_eq_right x]
  split
  next k =>
    rw [top_unit,at_unit,ite_eq_right]
    exact fun he => x (Prod.ext k.1.symm (top_inj h d k.2 he))
  exact map_zero _

lemma Packet.highest_ne (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) : proj (h+N+d) 1 (out d A B)≠0 := by
  obtain ⟨a,ha,eq⟩ := m.1
  rw [p.at_high hh m hd le_rfl,ite_eq_left rfl,←eq]
  let _ := char0
  rw [nsmul_eq_mul]
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  intro he
  have e := congrArg (atVec (topExp h d a.2)) (sub_eq_zero.mp he)
  rw [high_count,high_count,←hh _ ha,Prod.mk.eta] at e
  exact p.diff _ ha (Nat.cast_injective (R:=ℚ) e)

lemma Packet.sum_pos (p : Packet j A B) (m : highest A B N) : 0<N := by
  obtain ⟨a,ha,rfl⟩ := m.1
  have r := p.layer _ ha
  exact valid_sum r.2.1 (Multiset.card_pos.mp (p.pos.trans_eq r.2.2.symm))

lemma Packet.gone (p : Packet j A B) (hh : oneRoot A B h) (m : highest A B N)
    (hd : 0<d) (lt : h+N+d<t) : proj t 1 (out d A B)=0 := by
  rw [p.at_high hh m hd lt.le,ite_eq_right lt.ne]

end D7.Pole
