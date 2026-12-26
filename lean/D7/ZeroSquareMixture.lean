import D7.ZeroSquareRows

/-!
# Two terms of a linear combination of terminal products

The coefficients f and g below may be arbitrary polynomials depending
on the size. This covers all three entries of an actual zero child.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (y z : K) (f g : ℕ → Polynomial K)

def mixture (m : Row) :=
  f m.card * terminalSeries 1 z m + g m.card * terminalSeries y z m

def mixBase (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p
def mixA (p : ℕ) := (f p).coeff 1 + (g p).coeff 1 * y^p
def mixB (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p * y⁻¹
def mixC (p : ℕ) := 2*((f p).coeff 2 + (g p).coeff 2 * y^p)
def mixD (p : ℕ) := 2*((f p).coeff 1 + (g p).coeff 1 * y^p * y⁻¹)
def mixE (p : ℕ) := (f p).coeff 0 + (g p).coeff 0 * y^p * (y⁻¹)^2

def mixFirst (m : Row) :=
  (mixA y f g m.card + mixB y f g m.card * labelSum z m) / mixBase y f g m.card

def mixSecond (m : Row) :=
  (mixC y f g m.card + mixD y f g m.card * labelSum z m +
    mixE y f g m.card * (labelSum z m^2 - labelSum (z^2) m)) /
      mixBase y f g m.card - mixFirst y z f g m ^ 2

lemma mix_first_row : QuadraticRow z (mixFirst y z f g) := by
  intro p
  refine ⟨mixA y f g p / mixBase y f g p,mixB y f g p / mixBase y f g p,0,0,?_⟩
  intro m hm
  rw [mixFirst,hm]
  ring

lemma mix_second_row : QuadraticRow z (mixSecond y z f g) := by
  intro p
  let b := (mixBase y f g p)⁻¹
  let c := mixA y f g p * b
  let d := mixB y f g p * b
  refine ⟨mixC y f g p*b - c^2, mixD y f g p*b - 2*c*d,
    -(mixE y f g p*b), mixE y f g p*b - d^2,?_⟩
  intro m hm
  rw [mixSecond,mixFirst,hm]
  unfold c d b
  ring

lemma terms_at_one (z : K) (m : Row) :
    TwoTerms (terminalSeries 1 z m) 1 (labelSum z m) (-labelSum (z^2) m) := by
  simpa using terminals_two (y:=1) one_ne_zero z m

lemma mixture_zero (hy : y ≠ 0) (m : Row) :
    (mixture y z f g m).coeff 0 = mixBase y f g m.card := by
  rw [mixture,coeff_add,zero_product_coeff,zero_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,mul_one]
  rfl

lemma mixture_one (hy : y ≠ 0) (m : Row) :
    (mixture y z f g m).coeff 1 = mixA y f g m.card + mixB y f g m.card * labelSum z m := by
  rw [mixture,coeff_add,one_product_coeff,one_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,(terminals_two hy z m).slope,(terms_at_one z m).slope,mixA,mixB]
  ring

lemma mixture_two (hy : y ≠ 0) (m : Row) :
    2 * (mixture y z f g m).coeff 2 = mixC y f g m.card + mixD y f g m.card * labelSum z m +
      mixE y f g m.card * (labelSum z m^2 - labelSum (z^2) m) := by
  rw [mixture,coeff_add,two_product_coeff,two_product_coeff,(terminals_two hy z m).base,
    (terms_at_one z m).base,(terminals_two hy z m).slope,(terms_at_one z m).slope,mixC,mixD,mixE]
  linear_combination (f m.card).coeff 0 * (terms_at_one z m).twice +
    (g m.card).coeff 0 * (terminals_two hy z m).twice

lemma terms_mixture (hy : y ≠ 0) (m : Row) (hn : mixBase y f g m.card ≠ 0) :
    TwoTerms (mixture y z f g m) (mixBase y f g m.card) (mixFirst y z f g m) (mixSecond y z f g m) := by
  refine ⟨mixture_zero y z f g hy m,?_,?_⟩
  · rw [mixFirst,mul_div_cancel₀ _ hn,mixture_one y z f g hy]
  rw [mixSecond,add_sub_cancel,mul_div_cancel₀ _ hn,mixture_two y z f g hy]

theorem compare_mixture [CharZero K] {A B : Multiset Row} (h : RowStats z A B)
    (hy : y ≠ 0) (hn : ∀ p, 0 < p → mixBase y f g p ≠ 0) :
    SameTwo (A.map (mixture y z f g)).prod (B.map (mixture y z f g)).prod :=
  stats_prod h (mix_first_row y z f g) (mix_second_row y z f g)
    (fun m hm => terms_mixture y z f g hy m (hn _ hm))

end D7.Zero
