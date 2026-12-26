import D7.StateDeepLayer

/-!
# Comparing the first coefficients of the unselected products

Pair equal smaller rows and pair all remaining rows by width.
The shape-dependent first coefficient at width p is minus λ times
the loss. A smaller row makes the entire correction vanish.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

def pairedAt (p : ℕ) (c d : Row) := c.card=d.card ∧ (c.card<p → c=d)
def atLoss (p : ℕ) (l : ℚ) (c : Row) := if c.card=p then cutLoss l c else 0
def sumLoss (p : ℕ) (l : ℚ) (A : Multiset Row) := (A.map (atLoss p l)).sum

variable (l w : ℚ) {p : ℕ} {c d : Row} {A B : Multiset Row}

lemma base_terminal (hp : 0<p) (c : Row) :
    eval 0 (terminalProd (markB p l w) (1+X) c) = 1 ∧
      (terminalProd (markB p l w) (1+X) c).coeff 1 = c.card*l := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,coeff_one]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      eval_mul,linear_product,ih.1,ih.2,coeff_add,coeff_one,linear_product,
      markB,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,Multiset.card_cons]
    simp [selector,hp.ne']
    ring

lemma star_first (hp : 0<p) (c : Row) :
    (markStar p l w c).coeff 1 = w*(1+c.card*l) := by
  rw [markStar,linear_product,linear_product,(base_terminal l w hp c).1,
    (base_terminal l w hp c).2,coeff_add,coeff_one,coeff_C,coeff_X]
  simp
  ring

lemma low_first (hp : 0<p) (h : p≤c.card) :
    (markLeft p l w c).coeff 1 = w*(1+c.card*l)+
      (if c.card=p then l^(p+1) else 0) - l*atLoss p l c := by
  rw [markLeft,Nat.sub_eq_zero_of_le h,pow_zero,one_mul,coeff_add,star_first _ _ hp,
    coeff_X_pow_mul',atLoss]
  have zero : eval 0 (selector p l w) = l := by simp [selector,hp.ne']
  by_cases e : c.card=p
  · rw [ite_eq_left e,ite_eq_left e,e,Nat.sub_self,ite_eq_left (by decide : 0≤1),
      Nat.sub_zero,mul_assoc,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,eval_mul,zero,
      lens_at,cutLoss,e,pow_succ]
    ring
  rw [ite_eq_right e,ite_eq_right e]
  by_cases g : c.card-p≤1
  · rw [ite_eq_left g,show 1-(c.card-p)=0 by omega,coeff_zero_eq_eval_zero]
    simp
  rw [ite_eq_right g]
  ring

lemma paired_low (hp : 0<p) (h : pairedAt p c d) :
    eval 0 (markLeft p l w c)=eval 0 (markLeft p l w d) ∧
    w*((markLeft p l w c).coeff 1-(markLeft p l w d).coeff 1) =
      l*(atLoss p l d-atLoss p l c)*eval 0 (markLeft p l w c) := by
  refine ⟨by rw [left_zero,left_zero,h.1],?_⟩
  by_cases e : p≤c.card
  · rw [low_first _ _ hp e,low_first _ _ hp (e.trans_eq h.1),
      left_zero,ite_eq_left e,h.1]
    ring
  rw [h.2 (lt_of_not_ge e)]
  ring

lemma paired_first (hp : 0<p) (h : Multiset.Rel (pairedAt p) A B) :
    eval 0 (allLeft p l w A)=eval 0 (allLeft p l w B) ∧
    w*((allLeft p l w A).coeff 1-(allLeft p l w B).coeff 1) =
      l*(sumLoss p l B-sumLoss p l A)*eval 0 (allLeft p l w A) := by
  induction h with
  | zero => simp [allLeft,sumLoss]
  | @cons c d A B e _ ih =>
    obtain ⟨j,k⟩ := paired_low l w hp e
    simp only [allLeft,sumLoss,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      linear_product,eval_mul] at ih ⊢
    rw [←j,←ih.1]
    refine ⟨rfl,?_⟩
    linear_combination eval 0 (markLeft p l w c)*ih.2 +
      eval 0 ((A.map (markLeft p l w)).prod)*k

lemma pair_sizes (e : A.map Multiset.card = B.map Multiset.card)
    (lo : ∀ q, q<p → group A q=group B q) : Multiset.Rel (pairedAt p) A B := by
  let q := fun c : Row => c.card<p
  have small : A.filter q=B.filter q := by
    apply Multiset.ext.mpr
    intro c
    rw [Multiset.count_filter,Multiset.count_filter]
    split
    next h =>
      have k := congrArg (Multiset.count c) (lo c.card h)
      simpa only [group,Multiset.count_filter,ite_true] using k
    rfl
  have big : ((A.filter fun c => ¬q c).map Multiset.card) =
      ((B.filter fun c => ¬q c).map Multiset.card) := by
    rw [←Multiset.filter_add_not q A,←Multiset.filter_add_not q B,
      Multiset.map_add,Multiset.map_add,small] at e
    exact add_left_cancel e
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at big
  rw [←Multiset.filter_add_not q A,←Multiset.filter_add_not q B]
  exact ((Multiset.rel_eq.mpr small).mono (fun _ _ _ _ h => ⟨congrArg _ h,fun _ => h⟩)).add
    (big.mono fun _ hi _ _ h => ⟨h,fun t => ((Multiset.mem_filter.mp hi).2 t).elim⟩)

end D7.State
