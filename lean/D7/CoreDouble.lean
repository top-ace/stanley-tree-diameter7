import D7.CoreOne

/-! # Unequal reciprocal sums cannot give a cancelling allocation -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

lemma positive_pair {a b p q d f : ℚ} (ha : 0<a) (hb : 0<b) (hq : 0<q) (hd : 0≤d)
    (z : b*b*(a*(d-p))=a*a*(b*(f-q)))
    (l : b*b*(a*p-(p+a)*d)=a*a*(b*q-(q+b)*f)) :
    b*p=a*q := by
  have e : b*(d-p)=a*(f-q) := by
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linear_combination z
  have h : b*b*(p*d)=a*a*(q*f) := by linear_combination -l-z
  apply mul_right_cancel₀ (add_pos_of_nonneg_of_pos (mul_nonneg hb.le hd) (mul_pos ha hq)).ne'
  linear_combination (norm:=ring) h-a*q*e

variable {W U : RowRec.Side} {x y : Stats}

lemma same_ratio (d : Data W x) (e : Data U y) (hw : Positive W) (hu : Positive U)
    (w : W≠0) (u : U≠0)
    (z : ((y.A*y.A:ℕ):ℚ)*x.beta=((x.A*x.A:ℕ):ℚ)*y.beta)
    (l : ((y.A*y.A:ℕ):Laurent)*x.linear=((x.A*x.A:ℕ):Laurent)*y.linear) :
    RowRec.weight (RowRec.profile W)=RowRec.weight (RowRec.profile U) := by
  have q := congrArg atOne l
  rw [at_nat,at_nat,d.evaluate,e.evaluate,Nat.cast_mul,Nat.cast_mul] at q
  rw [Stats.beta,Stats.beta,Nat.cast_mul,Nat.cast_mul] at z
  have f := positive_pair (Nat.cast_pos.mpr (d.a_pos hw w))
    (Nat.cast_pos.mpr (e.a_pos hu u)) (Nat.cast_pos.mpr (e.p_pos hu))
    (Nat.cast_nonneg _) z q
  rw [d.ratio hw,e.ratio hu] at f
  apply mul_left_cancel₀ (mul_pos (Nat.cast_pos.mpr (d.p_pos hw))
    (Nat.cast_pos.mpr (e.p_pos hu)) : (0:ℚ)<x.P*y.P).ne'
  linear_combination -f

variable {s t : Side} {j : ℕ} {A B : Bag} {p : Poly}

lemma Relation.proportional (e : Relation j s t p A B)
    (a : leaves s=0) (b : leaves t=0) (hs : zeroRows s≠0) (ht : zeroRows t≠0)
    (d : Data (zeroRows s) x) (f : Data (zeroRows t) y) :
    ((y.A*y.A:ℕ):ℚ)*x.beta=((x.A*x.A:ℕ):ℚ)*y.beta ∧
    ((y.A*y.A:ℕ):Laurent)*x.linear=((x.A*x.A:ℕ):Laurent)*y.linear := by
  have r := e.eliminate (bare_fits e.toMoment d a hs) (bare_fits e.toMoment f b ht)
  simp only [bareProfile] at r
  have l := (nat_linear d.linear_form (y.A*y.A)).sub (nat_linear f.linear_form (x.A*x.A))
  apply And.imp sub_eq_zero.mp sub_eq_zero.mp
  apply e.toMoment.double e.nonzero l
  apply mul_right_cancel₀ (y_ne 1)
  rw [zero_mul,sub_smul,mul_smul,mul_smul,Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]
  linear_combination r

end D7.Seat
