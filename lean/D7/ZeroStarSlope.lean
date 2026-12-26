import D7.ZeroStarStill

/-!
# First reversed coefficient of the star's third entry

Every zero row contributes the same constant, namely -1. In its
linear coefficient the terms involving singleton rows and individual
labels are known. Only the sum of the terminal products remains.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z : ℚ)

lemma r_terminal (c : Row) :
    (terminalProd (C x*X) (C z) c).coeff 0=1 ∧
    (terminalProd (C x*X) (C z) c).coeff 1=x*labelSum z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,labelSum,coeff_one]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,←map_pow,
      zero_product_coeff,one_product_coeff,ih.1,ih.2]
    simp [coeff_one,one_product_coeff,labelSum,coeff_zero_eq_eval_zero,eval_pow]
    ring

def smallRow (c : Row) := if c.card=1 then terminalProd x z c else 0

lemma top_coeff {c : Row} (hc : 0<c.card) :
    (topDark (C x) (C z) X c).coeff 0= -1 ∧
    (topDark (C x) (C z) X c).coeff 1=
      smallRow x z c + x*terminalProd x z c-x-x*labelSum z c := by
  have e : terminalProd (C x) (C z) c=C (terminalProd x z c) := by
    simp [terminalProd,map_multiset_prod,Multiset.map_map]
  rw [topDark,e,coeff_sub,coeff_sub,zero_product_coeff,one_product_coeff,
    one_product_coeff,zero_product_coeff,(r_terminal x z c).1,(r_terminal x z c).2]
  simp [coeff_one,one_product_coeff,coeff_X_pow,hc.ne',smallRow,eq_comm]
  split_ifs <;> ring

lemma small_linear (c : Row) :
    smallRow x z c=(if 1=c.card then 1+x*labelSum z c else 0) := by
  by_cases h : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    simp [smallRow,terminalProd,labelSum]
  simp [smallRow,h,Ne.symm h]

lemma small_sum (A : Multiset Row) :
    (A.map (smallRow x z)).sum =
      ((RowRec.profile A).count 1:ℚ)+x*labelSum z (RowRec.group A 1).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.profile,RowRec.group,labelSum]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,small_linear,ih,RowRec.profile_cons,Multiset.count_cons]
    by_cases h : 1=c.card
    · simp [RowRec.group,←h,label_sum_add]
      ring
    simp [RowRec.group,h]

def slopeSum (A : Multiset Row) :=
  (A.map fun c => (topDark (C x) (C z) X c).coeff 1).sum

def termSum (A : Multiset Row) := (A.map (terminalProd x z)).sum

lemma slope_sum (s : Trunk.Side) :
    slopeSum x z (zeroRows s) =
      ((widths s).count 1:ℚ)+x*labelSum z (bucket s 1)+x*termSum x z (zeroRows s)
        -(zeroRows s).card • x-x*labelSum z (zeroRows s).sum := by
  have h : slopeSum x z (zeroRows s) = ((zeroRows s).map fun c =>
      smallRow x z c + x*terminalProd x z c-x-x*labelSum z c).sum := by
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl fun _ hc => (top_coeff x z (zero_row_positive hc)).2
  rw [h,Multiset.sum_map_sub,Multiset.sum_map_sub,Multiset.sum_map_add,
    Multiset.map_const',Multiset.sum_replicate,Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_left,label_total,small_sum]
  rfl

lemma top_product (A : Multiset Row) (ha : ∀ c ∈ A, 0<c.card) :
    ((A.map (topDark (C x) (C z) X)).prod).coeff 0=(-1:ℚ)^A.card ∧
    ((A.map (topDark (C x) (C z) X)).prod).coeff 1= -(-1:ℚ)^A.card*slopeSum x z A := by
  induction A using Multiset.induction_on with
  | empty => simp [slopeSum,coeff_one]
  | cons c A ih =>
    obtain ⟨b,l⟩ := top_coeff x z (ha c (Multiset.mem_cons_self ..))
    obtain ⟨m,n⟩ := ih (fun i hi => ha i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.map_cons,Multiset.prod_cons,zero_product_coeff,one_product_coeff,b,m,n,
      Multiset.card_cons,pow_succ,slopeSum,slopeSum,Multiset.map_cons,Multiset.sum_cons]
    constructor <;> ring

lemma third_first (hp : positive s=0) :
    (reversedThird (C x) (C z) X s).coeff 0=(-1:ℚ)^(zeroRows s).card ∧
    (reversedThird (C x) (C z) X s).coeff 1=
      -(-1:ℚ)^(zeroRows s).card*slopeSum x z (zeroRows s)+
        x*labelSum z (direct s)*(-1:ℚ)^(zeroRows s).card := by
  obtain ⟨b,l⟩ := top_product x z (zeroRows s) (fun _ h => zero_row_positive h)
  rw [reversedThird,hp,Multiset.map_zero,Multiset.prod_zero,mul_one,zero_product_coeff,
    one_product_coeff,b,l,(r_terminal x z _).1,(r_terminal x z _).2,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

lemma Spoked.third_change (e : Spoked s t u v) (hp : positive s=0) :
    (reversedThird (C x) (C z) X s - reversedThird (C x) (C z) X u).coeff 0=0 ∧
    (reversedThird (C x) (C z) X s - reversedThird (C x) (C z) X u).coeff 1=
      -(-1:ℚ)^(zeroRows s).card*x*(termSum x z (zeroRows s)-termSum x z (zeroRows u)) := by
  obtain ⟨b,l⟩ := third_first x z hp
  obtain ⟨c,m⟩ := third_first x z (e.left_empty hp)
  rw [coeff_sub,coeff_sub,b,c,l,m,slope_sum,slope_sum,e.count,e.tips,e.close,
    e.spokes,bucket_total_eq e.spokes e.close]
  constructor <;> ring

end D7.Zero
