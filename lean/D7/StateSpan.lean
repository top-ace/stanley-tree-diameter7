import D7.StateEqualProportions

/-!
# The linear star coefficient

Scale all label coordinates by a polynomial variable. At centre
variable one, the next coefficient consists of the actual terminal
multiset below the zero children and the head interval, both encoded
by the same injective curve.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (F form curve full rising)

def station (i : ℕ) : Bi := X*C (curve i)
def spanCost (h n : ℕ) := ∑ j ∈ Finset.range n, curve (h+j)

lemma span_linear (p q : Bi) :
    (p*q).coeff 1 = eval 0 p*q.coeff 1 + p.coeff 1*eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [zero_add,coeff_zero_eq_eval_zero]

lemma station_sum (c : Row) : form station c = X*C (form curve c) := by
  induction c using Multiset.induction_on with
  | empty => simp [form]
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons,←form,ih]
    simp [station,form,mul_add]

lemma station_value (A : Multiset Row) :
    eval 0 (eval 1 (full station A)) = 1 ∧
      (eval 1 (full station A)).coeff 1 = form curve A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [full,RowRec.product,form,coeff_one]
  | cons c A ih =>
    rw [full,Multiset.map_cons,RowRec.product_cons,←full,eval_mul,eval_add,eval_X,eval_C,
      station_sum,span_linear,eval_mul,eval_add,eval_mul,eval_X,zero_mul,eval_one,
      add_zero,ih.1,ih.2,coeff_add,coeff_X_mul _ 0,coeff_C,coeff_one,
      Multiset.sum_cons]
    simp [form,add_comm]

lemma station_rising (h n : ℕ) :
    eval 0 (eval 1 (rising station h n)) = 1 ∧
      (eval 1 (rising station h n)).coeff 1 = spanCost h n := by
  induction n with
  | zero => simp [rising,spanCost,coeff_one]
  | succ n ih =>
    rw [rising,Finset.prod_range_succ,←rising,eval_mul,eval_add,eval_X,eval_C,
      station,span_linear,eval_mul,eval_add,eval_mul,eval_X,zero_mul,eval_one,
      add_zero,ih.1,ih.2,coeff_add,coeff_X_mul _ 0,coeff_C,coeff_one,spanCost,spanCost,Finset.sum_range_succ]
    simp [add_comm]

lemma station_base (A : Multiset Row) :
    (full station A).map (evalRingHom 0) = X^A.card := by
  induction A using Multiset.induction_on with
  | empty => simp [full,RowRec.product]
  | cons c A ih =>
    rw [full,Multiset.map_cons,RowRec.product_cons,←full,Polynomial.map_mul,ih,station_sum]
    rw [Multiset.card_cons,pow_succ',Polynomial.map_add,map_X,map_C]
    simp

lemma station_coefficient (A : Multiset Row) (i : ℕ) :
    eval 0 ((full station A).coeff i) = if A.card=i then 1 else 0 := by
  change evalRingHom 0 _ = _
  rw [←coeff_map,station_base,coeff_X_pow]
  simp only [eq_comm]

lemma station_read (h : ℕ) (A : Multiset Row) :
    eval 0 (eval 1 (F h station A)) = 1 ∧
      (eval 1 (F h station A)).coeff 1 = form curve A.sum + spanCost h A.card := by
  have e : eval 1 (F h station A) - eval 1 (full station A) =
      ∑ i ∈ (full station A).support,
        (full station A).coeff i * (eval 1 (rising station h i)-1) := by
    rw [F,RowRec.transform_apply,eval_sum,eval_eq_sum (x:=1),sum_def,sum_def,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C,one_pow,mul_sub,mul_one]
  have hm : (full station A).Monic := RowRec.product_monic _
  have hn := natDegree_mem_support_of_ne_zero hm.ne_zero
  rw [RowRec.full_degree] at hn
  have h0 := congrArg (eval 0) e
  simp only [eval_sub,(station_value A).1,eval_finsetSum,eval_mul,
    (station_rising _ _).1,eval_one,sub_self,mul_zero,Finset.sum_const_zero] at h0
  have h1 := congrArg (fun p : Bi => p.coeff 1) e
  rw [coeff_sub,(station_value A).2,finsetSum_coeff] at h1
  refine ⟨sub_eq_zero.mp h0,?_⟩
  rw [Finset.sum_eq_single_of_mem _ hn] at h1
  · rw [span_linear,station_coefficient,ite_eq_left rfl,eval_sub,
      (station_rising _ _).1,eval_one,coeff_sub,(station_rising _ _).2,
      coeff_one,ite_eq_right one_ne_zero] at h1
    linear_combination h1
  intro i _ hi
  rw [span_linear,station_coefficient,ite_eq_right (Ne.symm hi),eval_sub,
    (station_rising _ _).1,eval_one,sub_self,mul_zero,zero_mul,add_zero]

def spanValue (s : Side) :=
  form curve (zeroRows s).sum + spanCost (Trunk.leaves s) (zeroRows s).card

theorem span_total {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    spanValue s+spanValue t = spanValue u+spanValue w := by
  obtain ⟨hu,hw⟩ := (recognize m).mp h
  have e := congrArg (eval 1) (Hub.positive_product station m h.1 h.2 hu hw)
  rw [eval_mul,eval_mul] at e
  have g := congrArg (fun p : Bi => p.coeff 1) e
  rw [span_linear,span_linear] at g
  simpa only [(station_read _ _).1,(station_read _ _).2,mul_one,one_mul,spanValue,add_comm]
    using g

end D7.State
