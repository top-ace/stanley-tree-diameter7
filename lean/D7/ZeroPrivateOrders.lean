import D7.ZeroPrivateLimit

/-!
# The size polynomial of the independent-zero variation

The constant term counts the positive children at the zero centre,
up to the indicator of an empty effective degree opposite it. If no
positive child is on the opposite side, the aggregate type table
also gives the effective degree directly, including degree zero.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def sizeWeight (a : Kind) := (X:R)^a.1-1
def sizeExcess (s : Trunk.Side) := ((litKinds s).map sizeWeight).sum
def sizeTest (s t : Trunk.Side) :=
  sizeExcess s + X^(effective t)*geometric ((zeroRows t).card+1)

lemma effective_degree (s : Trunk.Side) : degree s = effective s + (zeroRows s).card := by
  rw [direct_total,effective,zero_widths]
  omega

lemma eval_size (y : ℚ) (s : Trunk.Side) : eval y (sizeExcess s) = excessTypes y 1 s := by
  have h (A : Deck.Bag) :
      eval y ((A.map childType).map sizeWeight).sum =
        (A.map fun i => (y^i.2.card-1)*(1:ℚ)^i.1).sum := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,eval_add,ih,sizeWeight,
        eval_sub,eval_X_pow,eval_one,Multiset.map_cons,Multiset.sum_cons,one_pow,mul_one]
      rfl
  exact h _

lemma excess_zero (s : Trunk.Side) : eval 0 (sizeExcess s) = -((positive s).card : ℚ) := by
  rw [eval_size,excessTypes]
  have h : (positive s).map (fun i => ((0:ℚ)^i.2.card-1)*(1:ℚ)^i.1) =
      (positive s).map (fun _ => (-1:ℚ)) :=
    Multiset.map_congr rfl (fun i hi => by simp [zero_pow (positive_size hi).ne'])
  rw [h,Multiset.map_const',Multiset.sum_replicate]
  simp

lemma axis_geometric {y : ℚ} (hy : y≠0) (e r : ℕ) :
    ((1/y)^(r+1)-1)*y^(e+r) = (1/y-1)*(y^e*eval y (geometric (r+1))) := by
  have h := congrArg (eval y) (geometric_identity (r+1))
  rw [eval_mul,eval_sub,eval_one,eval_X,eval_sub,eval_one,eval_X_pow,pow_succ] at h
  rw [div_pow,one_pow,pow_succ,pow_add]
  field_simp
  linear_combination -h

lemma axis_formula {y : ℚ} (hy : y≠0) (s t : Trunk.Side) :
    visibleScore y 1 (fun _ => 1/y) s t = (1/y-1)*eval y (sizeTest s t) := by
  rw [visibleScore,weightTerm,allZero,Multiset.map_const',Multiset.prod_replicate,
    Multiset.card_cons,zero_widths,one_pow,mul_one,effective_degree t,axis_geometric hy,
    sizeTest,eval_add,eval_mul,eval_X_pow,eval_size,mul_add]

variable {s t u v : Trunk.Side}

lemma Quiet.size_test (m : Quiet s t u v) (ht : zeroRows t≠0) :
    sizeTest s t=sizeTest u v := by
  apply polynomial_on_grid
  intro y hy
  have k := m.axis ht hy
  have h := (zero_lt_one.trans hy).ne'
  rw [axis_formula h,axis_formula h] at k
  exact mul_left_cancel₀ (sub_ne_zero.mpr (fun e => hy.ne ((div_eq_one_iff_eq h).mp e))) k

lemma Quiet.child_counts (m : Quiet s t u v) (ht : zeroRows t≠0)
    (a : State.effective t≠0) (b : State.effective v≠0) :
    (positive s).card=(positive u).card ∧ (positive t).card=(positive v).card := by
  have h := congrArg (eval 0) (m.size_test ht)
  rw [sizeTest,sizeTest,eval_add,eval_add,eval_mul,eval_mul,eval_X_pow,eval_X_pow,
    zero_pow a,zero_pow b,zero_mul,zero_mul,add_zero,add_zero,excess_zero,excess_zero,
    neg_inj] at h
  have k := Nat.cast_injective (R:=ℚ) h
  have l := m.child_total
  rw [countBright,countBright,k] at l
  exact ⟨k,add_left_cancel l⟩

lemma Quiet.no_opposite_degree (m : Quiet s t u v) (ht : zeroRows t≠0)
    (a : positive t=0) (b : positive v=0) : degree t=degree v := by
  have h := congrArg (fun l => (l.map sizeWeight).sum) m.all_lit
  simp only [allLit,litKinds,a,b,Multiset.map_zero,add_zero,Multiset.map_cons,
    Multiset.sum_cons,sizeWeight] at h
  change X^degree t-1+sizeExcess s = X^degree v-1+sizeExcess u at h
  have k := m.size_test ht
  rw [sizeTest,sizeTest,m.counts,geometric,Finset.sum_range_succ,
    ←geometric,mul_add,mul_add,←pow_add,←pow_add] at k
  rw [effective_degree t,effective_degree v,m.counts] at h
  have hn := geometric_ne (show 0 < (zeroRows v).card from Multiset.card_pos.mpr
    (fun hv => ht (Multiset.card_eq_zero.mp (by rw [m.counts,hv];rfl))))
  have e : (X:R)^State.effective t * geometric (zeroRows v).card =
      X^State.effective v*geometric (zeroRows v).card := by linear_combination k-h
  rw [effective_degree t,effective_degree v,m.counts,power_inj (mul_right_cancel₀ hn e)]

end D7.Zero
