import D7.ZeroStarBalance
import D7.RowRecStarFar

/-!
# The last observable coefficient at a star

As a polynomial in x, the multiplier of the sum of terminal products
has nonzero constant coefficient. Its divisibility by x to the desired
order follows from the corresponding divisibility for the dark product.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (z : ℚ)

def starSumSeries (A : Multiset Row) := (A.map (terminalSeries 1 z)).sum

def starDarkSeries (A : Multiset Row) :=
  (A.map fun c => X*terminalSeries 1 z c+reversedParam z).prod

def starScale (s t : Trunk.Side) : R :=
  reversedParam z*(-1)^(zeroRows s).card*reversedParam z^(zeroRows t).card

lemma star_sum_eval (x : ℚ) (A : Multiset Row) :
    eval x (starSumSeries z A) = termSum x z A := by
  change evalRingHom x _=_
  rw [starSumSeries,map_multiset_sum,Multiset.map_map,termSum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl (fun c _ => terminal_sample x z c))

lemma star_dark_eval (x : ℚ) (A : Multiset Row) :
    eval x (starDarkSeries z A)=darkFactors x z ((z-1)⁻¹*(1+x)) A := by
  rw [starDarkSeries,eval_multiset_prod,Multiset.map_map,darkFactors]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c _
  rw [Function.comp_apply,eval_add,eval_mul,eval_X,terminal_sample,parameter_sample]
  rfl

theorem Spoked.still_series (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (hz : 1<z) :
    terminalSeries 1 z (direct s)*(starDarkSeries z (zeroRows s)-starDarkSeries z (zeroRows u))*
      (reversedParam z^(zeroRows t).card +
        X*C (z^leaves t)*starDarkSeries z (zeroRows t)) =
    starScale z s t*(starSumSeries z (zeroRows s)-starSumSeries z (zeroRows u)) := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro x hx
  change 0<x at hx
  change eval x _=eval x _
  have ha : (z-1)*((z-1)⁻¹*(1+x))=1+x := mul_inv_cancel_left₀ (sub_ne_zero.mpr hz.ne') _
  simp only [starScale,eval_mul,eval_add,eval_sub,eval_neg,eval_pow,eval_one,eval_X,eval_C,
    terminal_sample,parameter_sample,star_dark_eval,star_sum_eval]
  exact e.still_point x z _ hp ht eq ha hx.ne'

lemma star_scale_unit (hz : 1<z) (s t : Trunk.Side) : eval 0 (starScale z s t)≠0 := by
  have h : (z-1)⁻¹≠0 := inv_ne_zero (sub_ne_zero.mpr hz.ne')
  simp only [starScale,eval_mul,eval_pow,eval_neg,eval_one,parameter_sample,add_zero,mul_one]
  exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ h)

lemma star_order_cancel {p q : R} {n : ℕ} (hp : eval 0 p≠0) (h : X^n ∣ p*q) :
    X^n ∣ q := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hn : ¬X ∣ p := by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact hp
    have k : X ∣ p*q := (dvd_mul_right _ _).trans h
    obtain ⟨b,rfl⟩ := (prime_X.dvd_or_dvd k).resolve_left hn
    rw [mul_left_comm p] at h
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left X_ne_zero).mp h))

theorem Spoked.still_variation (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (hz : 1<z)
    (h : X^((zeroRows s).card+1) ∣ starDarkSeries z (zeroRows s)-starDarkSeries z (zeroRows u)) :
    X^((zeroRows s).card+1) ∣ starSumSeries z (zeroRows s)-starSumSeries z (zeroRows u) := by
  apply star_order_cancel (star_scale_unit z hz s t)
  rw [←e.still_series z hp ht eq hz]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

theorem Spoked.isolates_eq (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0) :
    zeroRows t=zeroRows v := by
  have hn : zeroRows t≠0 := fun k =>
    empty_width_lit e.trees.right (by simp [Trunk.widths,k]) (effective_zero ht).1
  exact RowRec.star_far e hn (e.squares hp ht)

theorem Spoked.remaining_G (e : Spoked s t u v) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) :
    RowRec.G RowRec.labels (zeroRows s)=RowRec.G RowRec.labels (zeroRows u) := by
  have h := RowRec.star_factors e.toOne
  rw [eq,show leaves t=leaves v from congrArg Prod.snd (e.head ht)] at h
  apply mul_right_cancel₀ _ h
  intro hz
  rw [RowRec.F,←map_zero (RowRec.transform RowRec.labels (leaves v))] at hz
  exact (RowRec.product_monic _).ne_zero (RowRec.transform_injective _ _ hz)

end D7.Zero
