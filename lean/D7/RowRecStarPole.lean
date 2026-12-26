import D7.RowRecStarEquation

/-!
# A regular form of the isolate pole for one edge

First work with an independent terminal variable z. The ordinary
variation is multiplied by the isolate denominator. All remaining
terms are regular at its zero, where the head label powers separate.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY posStars labelSum centreSum)
open Trunk (degree leaves)

variable {K : Type} [Field K]

def starTilt (y : K) := (constY y-varY K)/(varY K-1)

lemma tilt_rule (y : K) : constY y+starTilt y=varY K*(1+starTilt y) := by
  have h := sub_ne_zero.mpr (D7.Zero.varY_ne_one K)
  unfold starTilt
  field_simp
  ring

lemma starTilt_ne (y : K) : starTilt y≠0 :=
  div_ne_zero (sub_ne_zero.mpr (D7.Zero.variable_constant_ne y).symm)
    (sub_ne_zero.mpr (D7.Zero.varY_ne_one _))

lemma tilt_at (y r : K) (hr : r≠1) :
    AtValue r (starTilt y) ((y-r)/(r-1)) :=
  ((at_literal _ _).sub (at_var _)).div ((at_var _).sub (at_one _)) (sub_ne_zero.mpr hr)

lemma tilt_regular {y : K} (hy : y≠1) (reg : ∀ n : ℕ, 0<n → y^n≠1) :
    D7.Zero.RegularShares (constY y) (starTilt y) := by
  have v := tilt_at y y hy
  rw [sub_self,zero_div] at v
  intro p hp
  have k := (at_literal y y).pow p
  exact ⟨((at_one y).add (v.mul k)).nonzero (by simp),
    ((at_one y).sub k).nonzero (sub_ne_zero.mpr (reg p hp).symm)⟩

lemma tilt_labels (y r : K) (s : Trunk.Side) :
    AtValue r (centreSum (constY y) (varY K) s) (centreSum y r s) := by
  rw [D7.Zero.centre_value,D7.Zero.centre_value]
  exact at_sum _ _ _ fun i _ => ((at_literal _ _).pow i.1).mul ((at_var _).pow i.2)

lemma tilt_tips (r : K) (s : Trunk.Side) :
    AtValue r (tipCharge (varY K) s) (tipCharge r s) :=
  at_sum _ _ _ fun _ _ => (at_var _).pow _

lemma AtValue.head_coeff {r : K} {y a A P T k : RatY K} {y' a' A' P' T' k' : K}
    (h : AtValue r y y') (w : AtValue r a a') (u : AtValue r A A')
    (v : AtValue r P P') (q : AtValue r T T') (m : AtValue r k k') :
    AtValue r (headCoefficient y a A P T k) (headCoefficient y' a' A' P' T' k') := by
  have g := (at_one r).add (w.mul ((v.add u).sub (u.mul v)))
  exact ((g.mul q).mul ((h.mul m).sub (at_one r))).add
    (((m.mul u).mul ((at_one r).sub v)).mul (h.add (w.mul q)))

variable {s t u v : Trunk.Side}

lemma EdgePoint.cleared [Algebra ℚ (RatY K)] (e : EdgePoint s t u v)
    {y r : K} (hy : y≠0) (hy' : y≠1) (reg : ∀ n : ℕ, 0<n → y^n≠1)
    (hr : r≠1) (hp : (y-r)/(r-1)*y^spoke t= -1) (ne : r^leaves t≠r^leaves v) :
    (y^spoke t-y^spoke s)*(y*y^(posStars t).card-1)=
      y^degree s*(1-y^spoke s)*(y^(posStars t).card-1) := by
  have k := at_literal r y
  have b := tilt_at y r hr
  have l := (tilt_labels y r s).sub (tilt_labels y r u)
  have c := (tilt_tips r s).sub (tilt_tips r u)
  have x := k.pow (degree s)
  have p := k.pow (spoke s)
  have q := k.pow (spoke t)
  have m := k.pow (posStars t).card
  have f := ((at_one r).add (b.mul q)).mul
    (((x.mul ((at_one r).sub p)).mul l).add ((p.mul ((at_one r).sub x)).mul c))
  have z := f.add ((((at_var r).pow (leaves t)).sub ((at_var r).pow (leaves v))).mul
    (k.head_coeff b x p q m))
  have hn : constY y≠1 := by
    intro eq
    rw [eq] at k
    exact hy' (k.unique (at_one _))
  have he := e.equation (constY y) (varY K) (starTilt y) (constY_ne hy) hn
    (starTilt_ne _) (tilt_rule _) (tilt_regular hy' reg)
  unfold edgeInfo at he
  rw [he] at z
  have g := z.unique (at_zero _)
  rw [hp,add_neg_cancel,zero_mul,zero_add] at g
  have h := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)
  unfold headCoefficient edgeValue at h
  linear_combination h -
    ((y^spoke s+y^degree s-y^degree s*y^spoke s)*(y*y^(posStars t).card-1)+
      y^(posStars t).card*y^degree s*(1-y^spoke s)) * hp

lemma isolate_point {y : ℚ} (hy : 0<y) (hy' : y≠1) {n : ℕ} (hn : 0<n) :
    ∃ r : ℚ, 1<r ∧ (y-r)/(r-1)*y^n= -1 := by
  have sub : 0<(1-y)/(1-y^n) := by
    rcases lt_or_gt_of_ne hy' with h|h
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_one₀ hy.le h hn.ne'))
    exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (one_lt_pow₀ h hn.ne'))
  let r := 1+(1-y)/(1-y^n)*y^n
  have hr : 1<r := lt_add_of_pos_right _ (mul_pos sub (pow_pos hy _))
  refine ⟨r,hr,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr hr.ne')]
  have nz : 1-y^n≠0 := by intro h;rw [h,div_zero] at sub;exact lt_irrefl _ sub
  have hw := div_mul_cancel₀ (1-y) nz
  unfold r
  linear_combination y^n*hw

lemma EdgePoint.test (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    {y : ℚ} (hy : 0<y) (hy' : y≠1) :
    (y^spoke t-y^spoke s)*(y*y^(posStars t).card-1)=
      y^degree s*(1-y^spoke s)*(y^(posStars t).card-1) := by
  obtain ⟨r,hr,h⟩ := isolate_point hy hy' (spoke_positive e.single)
  apply e.cleared hy.ne' hy' _ hr.ne' h ((pow_right_strictMono₀ hr).injective.ne diff)
  intro n hn
  rcases lt_or_gt_of_ne hy' with k|k
  · exact (pow_lt_one₀ hy.le k hn.ne').ne
  exact (one_lt_pow₀ k hn.ne').ne'

end D7.RowRec
