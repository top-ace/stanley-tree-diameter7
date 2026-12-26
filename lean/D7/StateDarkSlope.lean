import D7.StateRegular

/-!
# Linear correction from singleton zero children

Subtract the two parent-state polynomials before taking the linear
coefficient. The common third-state term disappears. Multiplying
by yb-a keeps the resulting identity valid even on its zero locus.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma linear_product (p q : ℚ[X]) :
    (p*q).coeff 1 = eval 0 p * q.coeff 1 + p.coeff 1 * eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [coeff_zero_eq_eval_zero]

lemma product_slopes {α : Type} (r : ℚ) (f g : α → ℚ[X]) (d : α → ℚ)
    (s : Multiset α) (h₀ : ∀ i ∈ s, eval 0 (f i) = eval 0 (g i))
    (h₁ : ∀ i ∈ s, r * ((f i).coeff 1 - (g i).coeff 1) = d i * eval 0 (f i)) :
    eval 0 (s.map f).prod = eval 0 (s.map g).prod ∧
    r * ((s.map f).prod.coeff 1 - (s.map g).prod.coeff 1) =
      (s.map d).sum * eval 0 (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    obtain ⟨e,k⟩ := ih (fun j hj => h₀ j (Multiset.mem_cons_of_mem hj))
      (fun j hj => h₁ j (Multiset.mem_cons_of_mem hj))
    have a := h₀ i (Multiset.mem_cons_self _ _)
    have b := h₁ i (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      linear_product,eval_mul,←a,←e]
    refine ⟨trivial,?_⟩
    linear_combination eval 0 (f i)*k + eval 0 (s.map f).prod*b

variable (a b y : ℚ)

def adjustment (c : Row) :=
  if c.card=1 then (y*b-a) - (y-1)*(c.sum:ℚ) else 0

lemma dark_difference (c : Row) :
    darkPulse a b y 1 a c - darkPulse a b y y b c =
      X^c.card * ((1-C y)*shrunk a c +
        (pulse a-C y*pulse b)*(C y)^c.card*shrunk b c) := by
  rw [darkPulse,darkPulse,darkTerm,darkTerm,shrink,shrink,map_one]
  ring

lemma dark_slope {c : Row} (hc : 0 < c.card) :
    (y*b-a) * ((darkPulse a b y 1 a c).coeff 1 - (darkPulse a b y y b c).coeff 1) =
      adjustment a b y c * eval 0 (darkPulse a b y 1 a c) := by
  rw [←coeff_sub,dark_difference,coeff_X_pow_mul',dark_at_zero a b y 1 a hc]
  by_cases h : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    simp only [h,le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero,
      eval_add,eval_mul,eval_sub,eval_one,eval_C,shrunk_zero,
      adjustment,pow_one,residue,pulse,eval_X,Multiset.sum_singleton,
      Multiset.map_singleton,Multiset.prod_singleton]
    ring
  rw [ite_eq_right (by omega : ¬c.card ≤ 1),adjustment,ite_eq_right h,zero_mul,mul_zero]

def singleRows (s : Side) := (zeroRows s).filter fun c => c.card=1
def singleLabels (s : Side) := ((singleRows s).map Multiset.sum).sum

def correction (s : Side) :=
  ((singleRows s).card:ℚ) * (y*b-a) - (y-1)*(singleLabels s:ℚ)

lemma adjustment_sum (s : Side) :
    ((zeroRows s).map (adjustment a b y)).sum = correction a b y s := by
  unfold correction singleLabels singleRows
  generalize zeroRows s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases h : c.card=1 <;> simp [adjustment,h]
    ring

theorem dark_product_slope (s : Side) :
    (y*b-a) * ((darkProduct a b y 1 a s).coeff 1 - (darkProduct a b y y b s).coeff 1) =
      correction a b y s * darkScale a b y s := by
  rw [←adjustment_sum,←darkProduct_zero a b y 1 a]
  exact (product_slopes (y*b-a) (darkPulse a b y 1 a) (darkPulse a b y y b)
    (adjustment a b y) (zeroRows s)
    (fun c hc => (dark_at_zero a b y 1 a (zero_size hc)).trans
      (dark_at_zero a b y y b (zero_size hc)).symm)
    (fun c hc => dark_slope a b y (zero_size hc))).2

end D7.State

