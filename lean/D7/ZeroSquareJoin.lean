import D7.ZeroSquareTotal

/-!
# A quadratic determinant at equal profiles

Each diagonal product is known through order two. The mixed sums
containing state 1 are multiplied by X and need only one derivative.
The remaining mixed sum is recovered from the joined expression.
Its discriminant is the square of the antisymmetric minor.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {K : Type} [Field K] {f g p q : Polynomial K}

lemma SameTwo.add (h : SameTwo f g) (k : SameTwo p q) : SameTwo (f+p) (g+q) := by
  constructor <;> simp only [coeff_add,h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma SameTwo.sub (h : SameTwo f g) (k : SameTwo p q) : SameTwo (f-p) (g-q) := by
  constructor <;> simp only [coeff_sub,h.base,h.slope,h.quad,k.base,k.slope,k.quad]

lemma SameTwo.sq (h : SameTwo f g) : SameTwo (f^2) (g^2) := by
  rw [pow_two,pow_two]
  exact h.mul h

lemma SameTwo.cancel (h : SameTwo (f*p) (f*q)) (hn : f.coeff 0 ≠ 0) : SameTwo p q := by
  obtain ⟨b,l,d⟩ := h
  rw [zero_product_coeff,zero_product_coeff] at b
  have e := mul_left_cancel₀ hn b
  rw [one_product_coeff,one_product_coeff,e] at l
  have k := mul_left_cancel₀ hn (add_right_cancel l)
  rw [two_product_coeff,two_product_coeff,e,k] at d
  exact ⟨e,k,mul_left_cancel₀ hn (add_right_cancel d)⟩

abbrev ThreePoly (K : Type) [Field K] := Fin 3 → Polynomial K

def mixedPair (A B : ThreePoly K) (i j : Fin 3) := A i * B j + A j * B i
def minor (A B : ThreePoly K) := A 0 * B 2 - A 2 * B 0

structure Balanced (A B U V : ThreePoly K) : Prop where
  nz : ∀ i, (A i).coeff 0 ≠ 0
  left : ∀ i, (B i).coeff 0 = (A i).coeff 0
  right : ∀ i, (U i).coeff 0 = (A i).coeff 0
  last : ∀ i, (V i).coeff 0 = (A i).coeff 0
  diag : ∀ i, SameTwo (A i * B i) (U i * V i)

variable {A B U V : ThreePoly K}

lemma Balanced.sum_slope (h : Balanced A B U V) (i : Fin 3) :
    (A i).coeff 1 + (B i).coeff 1 = (U i).coeff 1 + (V i).coeff 1 := by
  have eq := (h.diag i).slope
  rw [one_product_coeff,one_product_coeff,h.left,h.right,h.last] at eq
  apply mul_left_cancel₀ (h.nz i)
  linear_combination eq

lemma Balanced.mixed (h : Balanced A B U V) (i j : Fin 3) :
    SameTwo (X * mixedPair A B i j) (X * mixedPair U V i j) := by
  constructor
  · simp
  · simp only [coeff_X_mul,mixedPair,coeff_add,zero_product_coeff,h.left,h.right,h.last]
  simp only [coeff_X_mul,mixedPair,coeff_add,one_product_coeff,h.left,h.right,h.last]
  linear_combination (A i).coeff 0 * h.sum_slope j + (A j).coeff 0 * h.sum_slope i

def knownPair (y a : K) (A B : ThreePoly K) :=
  C y * (A 0*B 0 + X*mixedPair A B 0 1 + X^2*(A 1*B 1)) +
    (1+X)*C a * (X*mixedPair A B 1 2 - (C y+X)*(A 2*B 2))

def joinedPair (y a : K) (A B : ThreePoly K) :=
  State.joined X X (C y) ((1+X)*C a) A B

lemma joined_pair (y a : K) (A B : ThreePoly K) :
    joinedPair y a A B = knownPair y a A B + C y * ((1+X)*C a) * mixedPair A B 0 2 := by
  simp [joinedPair,State.joined,Fin.sum_univ_three,State.vertex,State.transfer,knownPair,mixedPair]
  ring

lemma Balanced.known (h : Balanced A B U V) (y a : K) :
    SameTwo (knownPair y a A B) (knownPair y a U V) := by
  apply SameTwo.add
  · exact (SameTwo.refl _).mul (((h.diag 0).add (h.mixed 0 1)).add
      ((SameTwo.refl _).mul (h.diag 1)))
  exact (SameTwo.refl _).mul ((h.mixed 1 2).sub ((SameTwo.refl _).mul (h.diag 2)))

lemma Balanced.missing (h : Balanced A B U V) {y a : K} (hy : y ≠ 0) (ha : a ≠ 0)
    (he : joinedPair y a A B = joinedPair y a U V) :
    SameTwo (mixedPair A B 0 2) (mixedPair U V 0 2) := by
  have e : SameTwo (joinedPair y a A B) (joinedPair y a U V) := by
    rw [he]
    exact SameTwo.refl _
  have eq := e.sub (h.known y a)
  rw [joined_pair,joined_pair,add_sub_cancel_left,add_sub_cancel_left] at eq
  exact eq.cancel (by simp [coeff_zero_eq_eval_zero,eval_mul,hy,ha])

lemma minor_square (A B : ThreePoly K) :
    minor A B ^ 2 = mixedPair A B 0 2 ^ 2 - 4 * ((A 0 * B 0) * (A 2 * B 2)) := by
  unfold minor mixedPair
  ring

theorem Balanced.minor_sq (h : Balanced A B U V) {y a : K} (hy : y ≠ 0) (ha : a ≠ 0)
    (he : joinedPair y a A B = joinedPair y a U V) :
    (minor A B).coeff 1 ^ 2 = (minor U V).coeff 1 ^ 2 := by
  have k : SameTwo (minor A B ^ 2) (minor U V ^ 2) := by
    rw [minor_square,minor_square]
    exact (h.missing hy ha he).sq.sub
      ((SameTwo.refl _).mul ((h.diag 0).mul (h.diag 2)))
  have l : (minor A B).coeff 0 = 0 := by
    simp only [minor,coeff_sub,zero_product_coeff,h.left]
    ring
  have r : (minor U V).coeff 0 = 0 := by
    simp only [minor,coeff_sub,zero_product_coeff,h.right,h.last]
    ring
  have eq := k.quad
  simpa only [sq,two_product_coeff,l,r,mul_zero,zero_mul,zero_add,add_zero] using eq

end D7.Zero
