import D7.StateSizeTie

/-!
# The next coefficient two widths below a minimum

When no zero row on the bare side has width p or p+1, the two dark
products there agree through first order. The remaining part of the
unselected product can be taken over the union of the zero rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def allLeft (p : ℕ) (l w : ℚ) (A : Multiset Row) := (A.map (markLeft p l w)).prod
def allRight (p : ℕ) (l w : ℚ) (A : Multiset Row) := (A.map (piece p l w)).prod
def lowHead (p : ℕ) (l w : ℚ) (d : Row) :=
  selector p l w ^ d.card * (1+X)^d.sum

variable {p : ℕ} (l w : ℚ) {s t u v : Side}

lemma deep_side (hp : 0<p) (hw : w ≠ 0) (a : above (p+2) s) (b : effective s=0) :
    eval 0 (markSum p l w s)=0 ∧
    eval 0 (markSideR p l w s)=eval 0 (markSideL p l w s) ∧
    (markSum p l w s).coeff 1 =
      (l-Trunk.leaves s)*eval 0 (markSideR p l w s) ∧
    (markSideR p l w s).coeff 1 =
      (markSideL p l w s).coeff 1+Trunk.leaves s*eval 0 (markSideL p l w s) := by
  obtain ⟨i,j,g⟩ := bare_sum l w a.weaken hp b
  have z : eval 0 (markSideL p l w s) = w^(zeroRows s).card := by
    rw [mark_side_low _ _ _ hp,visibleL,ite_eq_left
      (show tall p s from ⟨(bare_parts b).2,a.weaken.weaken⟩),
      (bare_parts b).1,Multiset.card_zero,pow_zero,one_mul]
  rw [fall,next_absent l a,sub_zero,mul_comm (l-Trunk.leaves s),mul_assoc] at g
  have k := mul_left_cancel₀ hw g
  have q : (markV l).coeff 1 = l := by
    rw [markV,coeff_sub,linear_product,coeff_one]
    simp
  refine ⟨i,j.trans z.symm,by rw [j,k],?_⟩
  rw [markSum,coeff_add,linear_product,q,j,show eval 0 (markV l)= -1 by simp [markV]] at k
  rw [z]
  linear_combination -k

lemma deep_left (p : ℕ) (b : effective s=0) (q : positive t=0) :
    markSideL p l w s*markSideL p l w t =
      lowHead p l w (direct t) * allLeft p l w (zeroRows s+zeroRows t) := by
  simp only [markSideL,(bare_parts b).1,(bare_parts b).2,q,Multiset.map_zero,
    Multiset.prod_zero,Multiset.card_zero,Multiset.sum_zero,pow_zero,one_mul,mul_one,
    lowHead,allLeft,Multiset.map_add,Multiset.prod_add]
  ring

lemma deep_right (p : ℕ) (b : effective s=0) (q : positive t=0) :
    visibleR p l w s*visibleR p l w t =
      residue l (direct t)*allRight p l w (zeroRows s+zeroRows t) := by
  rw [visibleR,visibleR,bare_bright b]
  simp only [brightLoss,unpadded,q,Multiset.map_zero,Multiset.prod_zero,one_mul,mul_one,
    allRight,Multiset.map_add,Multiset.prod_add]
  ring

lemma deep_roof (hp : 0<p) (hw : w ≠ 0) (a : above (p+2) s)
    (b : effective s=0) (q : positive t=0) :
    (markRoof p l w s t).coeff 1 =
      (l-Trunk.leaves s)*residue l (direct t)*allRight p l w (zeroRows s+zeroRows t) +
      Trunk.leaves s*eval 0 (lowHead p l w (direct t)*allLeft p l w (zeroRows s+zeroRows t)) +
      (lowHead p l w (direct t)*allLeft p l w (zeroRows s+zeroRows t)).coeff 1 := by
  obtain ⟨i,j,g,k⟩ := deep_side l w hp hw a b
  rw [mul_assoc (l-Trunk.leaves s),←deep_right l w p b q,←deep_left l w p b q,
    ←mark_side_high _ _ _ hp,←mark_side_high _ _ _ hp,markRoof,coeff_add,
    linear_product,linear_product,linear_product,eval_mul,i,g,j,k]
  ring

end D7.State
