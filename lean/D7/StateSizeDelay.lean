import D7.StateSizeThreshold

/-!
# First correction below the bare minimum

Multiplication by the marker avoids division at zero. The common
third-state derivative cancels, leaving the sum of the losses of
exactly the rows one size above the selected width.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def nextLoss (p : ℕ) (l : ℚ) (c : Row) := if c.card=p+1 then cutLoss l c else 0
def nextCharge (p : ℕ) (l : ℚ) (s : Side) := ((zeroRows s).map (nextLoss p l)).sum
def fall (p : ℕ) (l w : ℚ) (s : Side) :=
  (l-Trunk.leaves s)*w-nextCharge p l s

variable (l w : ℚ) {p : ℕ} {s t : Side} {c : Row}

lemma next_nonnegative (p : ℕ) (h : rich l s) : 0≤nextCharge p l s := by
  apply Multiset.sum_nonneg
  intro i hi
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
  rw [nextLoss]
  split
  · exact (h.loss hc).le
  exact le_rfl

lemma next_absent (a : above (p+2) s) : nextCharge p l s=0 := by
  apply Multiset.sum_eq_zero
  intro i hi
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
  have := a c hc
  exact ite_eq_right (by omega : c.card ≠ p+1)

lemma higher_zero (h : p+1≤c.card) (hp : 0<p) :
    eval 0 (markLeft p l w c) = w ∧ eval 0 (markRight p l w c) = w := by
  rw [left_zero,right_zero _ _ _ hp,piece]
  simp [show p≤c.card by omega,show ¬c.card<p by omega,show c.card ≠ p by omega]

lemma higher_gap (h : p+1≤c.card) (hp : 0<p) :
    (markRight p l w c).coeff 1 - (markLeft p l w c).coeff 1 = nextLoss p l c := by
  rw [←coeff_sub,markRight,markLeft,add_sub_add_right_eq_sub,←mul_sub,coeff_X_pow_mul']
  by_cases e : c.card=p+1
  · rw [show c.card-p=1 by omega,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
      eval_sub,mark_ord_at _ _ _ hp,nextLoss,ite_eq_left e]
    simp
  rw [ite_eq_right (by omega : ¬ c.card-p≤1),nextLoss,ite_eq_right e]

lemma higher_products (a : above (p+1) s) (hp : 0<p) :
    eval 0 ((zeroRows s).map (markLeft p l w)).prod = w^(zeroRows s).card ∧
    eval 0 ((zeroRows s).map (markRight p l w)).prod = w^(zeroRows s).card ∧
    w * (((zeroRows s).map (markRight p l w)).prod.coeff 1 -
      ((zeroRows s).map (markLeft p l w)).prod.coeff 1) =
      nextCharge p l s * w^(zeroRows s).card := by
  have k := product_slopes w (markRight p l w) (markLeft p l w) (nextLoss p l) (zeroRows s)
    (fun i hi => ((higher_zero l w (a i hi) hp).2).trans (higher_zero l w (a i hi) hp).1.symm)
    (fun i hi => by rw [higher_gap l w (a i hi) hp,(higher_zero l w (a i hi) hp).2,mul_comm])
  have e : eval 0 ((zeroRows s).map (markRight p l w)).prod = w^(zeroRows s).card := by
    rw [eval_multiset_prod,Multiset.map_map]
    have g : (zeroRows s).map (eval 0 ∘ markRight p l w) = (zeroRows s).map (fun _ => w) :=
      Multiset.map_congr rfl fun i hi => (higher_zero l w (a i hi) hp).2
    rw [g,Multiset.map_const',Multiset.prod_replicate]
  exact ⟨k.1.symm.trans e,e,k.2.trans (congrArg (_ * ·) e)⟩

lemma bare_sum (a : above (p+1) s) (hp : 0<p) (b : effective s=0) :
    eval 0 (markSum p l w s) = 0 ∧
    eval 0 (markSideR p l w s) = w^(zeroRows s).card ∧
    w*(markSum p l w s).coeff 1 = fall p l w s * w^(zeroRows s).card := by
  obtain ⟨i,j,g⟩ := higher_products l w a hp
  have v : eval 0 (markV l) = -1 := by simp [markV]
  have q : (markV l).coeff 1 = l := by
    rw [markV,coeff_sub,linear_product,coeff_one]
    simp
  simp only [markSum,markSideL,markSideR,(bare_parts b).1,(bare_parts b).2,
    Multiset.card_zero,Multiset.sum_zero,pow_zero,Multiset.map_zero,
    Multiset.prod_zero,lensRow,one_mul,mul_one]
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,
    one_mul,i,j,v,coeff_add,linear_product,linear_product,v,eval_pow,eval_add,eval_one,
    eval_X,add_zero,one_pow,j,q,coeff_one_add_X_pow,Nat.choose_one_right]
  unfold fall
  refine ⟨by ring,rfl,?_⟩
  rw [eval_mul,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,j]
  linear_combination -g

lemma lower_roof (a : above (p+1) s) (hp : 0<p) (b : effective s=0)
    (t : Side) (h : ¬tall p t) :
    w*(markRoof p l w s t).coeff 1 =
      fall p l w s * w^(zeroRows s).card * visibleR p l w t +
      w*w^(zeroRows s).card*(markSideL p l w t).coeff 1 := by
  obtain ⟨i,j,g⟩ := bare_sum l w a hp b
  rw [markRoof,coeff_add,linear_product,linear_product,i,j,mark_side_high _ _ _ hp,
    mark_side_low _ _ _ hp,visibleL,ite_eq_right h]
  linear_combination visibleR p l w t*g

end D7.State
