import D7.ZeroPrivateDegree

/-!
# Identifying the degree of the isolated centre

At y = 2 each degree gives a different linear denominator in z.
At its zero the sum of all positive-child excess terms is strictly
positive, so the other polynomial must have the same denominator.
This proves the degree equality even when several rows have equal size.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def privatePole (p : ℕ) : R := X-1+(2-X)*C ((2:ℚ)^p)
def privateSignal (s : Trunk.Side) : R :=
  ((positive s).map fun j => C ((2:ℚ)^j.2.card-1)*X^j.1).sum

lemma pole_value (z : ℚ) (p : ℕ) :
    eval z (privatePole p) = z-1+(2-z)*2^p := by simp [privatePole,eval_mul]

lemma signal_value (z : ℚ) (s : Trunk.Side) :
    eval z (privateSignal s)=excessTypes 2 z s := by
  have h (A : Deck.Bag) :
      eval z (A.map fun j => C ((2:ℚ)^j.2.card-1)*X^j.1).sum =
        (A.map fun j => ((2:ℚ)^j.2.card-1)*z^j.1).sum := by
    induction A using Multiset.induction_on with
    | empty => simp
    | cons a A ih => rw [Multiset.map_cons,Multiset.sum_cons,eval_add,eval_mul,eval_C,eval_X_pow,
        ih,Multiset.map_cons,Multiset.sum_cons]
  exact h _

lemma rational_sum_gt (l : Multiset ℚ) (h : ∀ i ∈ l, 0 < i) (hn : l≠0) : 0<l.sum := by
  induction l using Multiset.induction_on with
  | empty => contradiction
  | cons i l ih =>
    rw [Multiset.sum_cons]
    have hi := h i (Multiset.mem_cons_self ..)
    by_cases m : l=0
    · simpa [m] using hi
    exact add_pos hi (ih (fun a ha => h a (Multiset.mem_cons_of_mem ha)) m)

lemma signal_pos {z : ℚ} (hz : 0<z) {s : Trunk.Side} (hs : positive s≠0) :
    0 < eval z (privateSignal s) := by
  rw [signal_value,excessTypes]
  apply rational_sum_gt
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp ha
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (positive_size hj).ne')) (pow_pos hz _)
  exact fun h => hs (Multiset.map_eq_zero.mp h)

lemma ratio_denominator {z g : ℚ} (hg : 0<g) (he : 2+g=z*(1+g)) (p : ℕ) :
    (rateRatio 2 g p-1)*eval z (privatePole p) = -(g*(z-1)/2)*2^p := by
  have h : 2-z = g*(z-1) := by linear_combination he
  have a := (normal_pos (by norm_num : (0:ℚ)<2) hg p).ne'
  rw [rateRatio,ratio,pole_value,h]
  unfold normal at a ⊢
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma Quiet.pole_identity (e : Quiet s t u v) (ht : zeroRows t≠0) :
    C ((2:ℚ)^degree s) * privatePole (degree u) * privateSignal s =
      C ((2:ℚ)^degree u) * privatePole (degree s) * privateSignal u := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (by norm_num : (1:ℚ)<2)).mono
  intro z hz
  obtain ⟨g,hg,he⟩ := incidence_parameter hz.1 hz.2
  have k := e.excess_eq ht (by norm_num) hg he
  change eval z _ = eval z _
  rw [eval_mul,eval_mul,eval_mul,eval_mul,eval_C,eval_C,signal_value,signal_value]
  apply mul_left_cancel₀ (neg_ne_zero.mpr (show g*(z-1)/2 ≠ 0 from
    div_ne_zero (mul_ne_zero hg.ne' (sub_ne_zero.mpr hz.1.ne')) two_ne_zero))
  linear_combination eval z (privatePole (degree u))*eval z (privatePole (degree s))*k -
    eval z (privatePole (degree u))*excessTypes 2 z s * ratio_denominator hg he (degree s) +
    eval z (privatePole (degree s))*excessTypes 2 z u * ratio_denominator hg he (degree u)

lemma pole_site {d : ℕ} (hd : 0<d) :
    ∃ z : ℚ, 0<z ∧ z ≠ 2 ∧ eval z (privatePole d)=0 := by
  have h : 1 < (2:ℚ)^d := one_lt_pow₀ (by norm_num) hd.ne'
  have q := sub_pos.mpr h
  refine ⟨2+1/(2^d-1),by positivity,?_,?_⟩
  · exact (lt_add_of_pos_right _ (by positivity)).ne'
  rw [pole_value]
  field_simp
  ring

theorem Quiet.first_degree (e : Quiet s t u v) (ht : zeroRows t≠0) : degree s=degree u := by
  obtain ⟨z,hz,hz2,hp⟩ := pole_site (d:=degree s) (centre_positive e.trees.left)
  have k := congrArg (eval z) (e.pole_identity ht)
  rw [eval_mul,eval_mul,eval_mul,eval_mul,hp,mul_zero,zero_mul,eval_C] at k
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right
    (signal_pos hz e.active).ne')).resolve_left (by positivity)
  rw [pole_value] at hp he
  exact (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective
    (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hz2)) (add_left_cancel (hp.trans he.symm)))

end D7.Zero
