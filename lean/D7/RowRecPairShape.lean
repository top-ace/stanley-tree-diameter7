import D7.RowRecShape
import D7.TwoSizes

/-!
# The two-size case in the original variable

The diagonal terms cancel identically. The two off-diagonal terms
give a linear polynomial; deleting its constant leaves one scalar.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l x y : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.pair_sum (e : Obstruction L j l f g c T)
    (ne : x≠y) (hs : L.toFinset={x,y}) (hx : L.count x=l) (hy : L.count y=l)
    (hl : j+1=l) :
    T = C (f x*g y)*lin x + C (f y*g x)*lin y := by
  have hW := pair_column (L:=L+L) (l:=l+l) ne
    (by rw [Multiset.toFinset_add,Finset.union_idempotent,hs])
    (by rw [Multiset.count_add,hx]) (by rw [Multiset.count_add,hy])
    (show j+l≤l+l by omega) c
  have hc₁ := eq_neg_of_add_eq_zero_left (e.cancel (p:=x) (by have := e.start; omega))
  have hc₂ := eq_neg_of_add_eq_zero_left (e.cancel (p:=y) (by have := e.start; omega))
  apply mul_left_cancel₀ (base_monic L).ne_zero
  rw [e.total,pair_column ne hs hx hy e.order,pair_column ne hs hx hy le_rfl,hW,
    pair_base ne hs hx hy,show l+l-(j+l)=1 by omega,show l-j=1 by omega, Nat.sub_self,
    hc₁,hc₂,pow_add,pow_add]
  simp only [map_neg,map_mul]
  ring

def firstPair (x y z : ℚ) (l : ℕ) : Poly :=
  Low.lin x*Low.lin y^l+C z*Low.lin y*Low.lin x^l

def secondPair (x y z : ℚ) (l : ℕ) : Poly := C z*Low.lin y^l-Low.lin x^l

def pairEquation (x y z : ℚ) (l : ℕ) : Prop :=
  (Low.lin x^l*Low.lin y^l-C ((x*y)^l))*C (z^2-1)*X =
    (firstPair x y z l - C (x*y^l+z*y*x^l)) *
    (secondPair x y z l - C (z*y^l-x^l))

lemma normalize_pair (x y z a b : ℚ) (l : ℕ) (ha : a≠0) (hb : b≠0)
    (cross : (Low.lin x^l*Low.lin y^l).divX *
      (C (a*(-b))*Low.lin x+C ((z*a)*(z*b))*Low.lin y).divX =
      (C a*(Low.lin x*Low.lin y^l)+C (z*a)*(Low.lin y*Low.lin x^l)).divX *
      (C (z*b)*Low.lin y^l+C (-b)*Low.lin x^l).divX) :
    pairEquation x y z l := by
  have h := cross_raw cross
  simp only [Low.lin,eval_mul,eval_add,eval_pow,eval_X,eval_C,zero_add] at h
  unfold pairEquation firstPair secondPair Low.lin
  apply mul_left_cancel₀ (C_eq_zero.not.mpr (mul_ne_zero ha hb) : (C (a*b):Poly) ≠ 0)
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_one,mul_pow] at h ⊢
  linear_combination h

lemma Obstruction.pair_equation (e : Obstruction L j l f g c T)
    (ne : x≠y) (ha : active L c={x,y}) (hs : L.toFinset={x,y})
    (hx : L.count x=l) (hy : L.count y=l) (hl : j+1=l) :
    ∃ z : ℚ, z≠0 ∧ pairEquation x y z l := by
  have hj := e.start
  have ex := e.cancel (p:=x) (by omega)
  have ey := e.cancel (p:=y) (by omega)
  have nzx := (active_mem.mp (show x ∈ active L c by rw [ha]; simp)).2
  have nzy := (active_mem.mp (show y ∈ active L c by rw [ha]; simp)).2
  have hfx : f x≠0 := fun h => nzx (by simpa [h] using ex)
  have hfy : f y≠0 := fun h => nzy (by simpa [h] using ey)
  have hgy : g y≠0 := fun h => nzy (by simpa [h] using ey)
  let z := f y/f x
  have hfy' : f y = z*f x := (div_mul_cancel₀ _ hfx).symm
  have hgx : g x = z*(-g y) := by
    have hc := e.opposite ne ha
    unfold z
    field_simp
    linear_combination ex+ey-hc
  refine ⟨z,div_ne_zero hfy hfx,?_⟩
  apply normalize_pair x y z (f x) (-g y) l hfx (neg_ne_zero.mpr hgy)
  have h := e.cross
  rw [e.pair_sum ne hs hx hy hl,pair_base ne hs hx hy,pair_column ne hs hx hy e.order,
    pair_column ne hs hx hy le_rfl,show l-j=1 by omega,Nat.sub_self,pow_one,pow_one,
    pow_zero,pow_zero,one_mul,one_mul,hfy',hgx] at h
  rw [neg_neg]
  exact h

end D7.RowRec
