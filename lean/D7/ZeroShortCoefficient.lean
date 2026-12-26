import D7.ZeroSplitSecond

/-!
# The remaining coefficient for one zero child

After cancelling a(1+a)Y^p, the coefficient of the possible exchange
between the centre and its only zero child can be tested at Y = Z.
At that point a = 0; the one surviving product is nonzero. The two
weights may coincide and no size is required to occur on the other side.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def exchangeTerm {K : Type} [Field K] (y a : K) (s t : Trunk.Side) (p : ℕ) :=
  centreW y a s t - childW y a s t p +
    childW y a t s p - childW y a t s (Trunk.degree s)

def remaining {K : Type} [CommRing K] (g x u P r : K) :=
  g*u*(u-x)*P*(1-u)*(1-x) - r*(1-2*u+u*x)*(1+g*x)*(1+g*u)

lemma exchange_algebra {K : Type} [Field K] (g x u P r : K)
    (hx : 1-x ≠ 0) (hu : 1-u ≠ 0) (fx : 1+g*x ≠ 0) (fu : 1+g*u ≠ 0) :
    let A := g*(u*(1-x))*(P-r)
    let B := g*r*((1+g*x)-u*(1-x))
    let W := (1+g*x)*P + g*(u*(1-x)*P+(1+g*x)*r-u*(1-x)*r)
    (A - (W*(g*x/(1+g*x))-A*(g*x/(1+g*x) - (-x)/(1-x))) +
      (W*(g*x/(1+g*x))-B*(g*x/(1+g*x) - (-x)/(1-x))) -
      (W*(g*u/(1+g*u))-B*(g*u/(1+g*u) - (-u)/(1-u)))) *
      ((1+g*x)*(1+g*u)*(1-u)*(1-x)) = g*(1+g)*x*remaining g x u P r := by
  dsimp only
  field_simp
  unfold remaining
  ring

lemma exchange_formula {K : Type} [Field K] (y a : K) (reg : RegularShares y a)
    {s : Trunk.Side} (t : Trunk.Side) {p : ℕ} (hm : widths s = {p})
    (hd : 0 < Trunk.degree s) :
    exchangeTerm y a s t p *
      (offFactor y a p * offFactor y a (Trunk.degree s) * onFactor y (Trunk.degree s) * onFactor y p) =
    a*(1+a)*y^p * remaining a (y^p) (y^Trunk.degree s) (plain y a t) (chosen y t) := by
  have hp : 0 < p := widths_positive s p (by simp [hm])
  obtain ⟨fx,hx⟩ := reg p hp
  obtain ⟨fu,hu⟩ := reg _ hd
  have f : plain y a s = 1+a*y^p := by simp [plain,offWeight,hm,offFactor]
  have g : chosen y s = y^Trunk.degree s * (1-y^p) := by simp [chosen,onWeight,hm,onFactor]
  simp only [exchangeTerm,childW]
  rw [totalW_swap y a t s]
  simp only [centreW,totalW,f,g,gap,phi,psi,offFactor,onFactor]
  exact exchange_algebra a (y^p) (y^Trunk.degree s) (plain y a t) (chosen y t) hx hu fx fu

lemma diagonal_tilt : eval formalZ (tiltPoly formalZ) = 0 := by
  simp [tiltPoly,eval_mul]

lemma label_pow_ne {p : ℕ} (hp : 0 < p) : 1 - formalZ^p ≠ 0 :=
  (formal_shares (0:ℚ) p hp).2

lemma diagonal_quadratic {d : ℕ} (hd : 0 < d) (p : ℕ) :
    1-2*formalZ^d+formalZ^d*formalZ^p ≠ 0 := by
  have e : 1-2*formalZ^d+formalZ^d*formalZ^p =
      embedY ℚ (1-2*X^d+X^d*X^p) := by
    simp only [formalZ,varY,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat]
  rw [e]
  apply embedY_ne
  intro h
  have k := congrArg (eval 0) h
  simp [eval_mul,eval_pow,zero_pow hd.ne'] at k

lemma remaining_nonzero {d : ℕ} (hd : 0 < d) (t : Trunk.Side) (p : ℕ) :
    remaining formalA (formalY^p) (formalY^d) (plain formalY formalA t) (chosen formalY t) ≠ 0 := by
  let f := columnProduct (tiltPoly formalZ) (widths t)
  let q := X^Trunk.degree t * columnProduct (-1 : Polynomial LabelField) (widths t)
  have h : remaining formalA (formalY^p) (formalY^d) (plain formalY formalA t) (chosen formalY t) =
      embedY LabelField (remaining (tiltPoly formalZ) (X^p) (X^d) f q) := by
    rw [formalY,formalA,plain_column,chosen_column]
    simp only [remaining,tilt,varY,f,q,map_one,map_add,map_sub,map_mul,map_pow,map_ofNat]
  have hq : eval formalZ q ≠ 0 := by
    rw [show q = X^Trunk.degree t * columnProduct (-1 : Polynomial LabelField) (widths t) from rfl,
      eval_mul,eval_pow,eval_X,columnProduct,eval_multiset_prod,Multiset.map_map]
    apply mul_ne_zero (pow_ne_zero _ (varY_ne ℚ))
    apply Multiset.prod_ne_zero
    intro e
    obtain ⟨i,hi,he⟩ := Multiset.mem_map.mp e
    apply label_pow_ne (widths_positive t i hi)
    simpa [eval_mul,eval_pow,sub_eq_add_neg] using he
  rw [h]
  apply embedY_ne
  intro eq
  have e := congrArg (eval formalZ) eq
  simp [remaining,eval_mul,eval_pow,diagonal_tilt,hq,diagonal_quadratic hd p] at e

theorem exchange_nonzero {s : Trunk.Side} (t : Trunk.Side) {p : ℕ} (hm : widths s = {p})
    (hd : 0 < Trunk.degree s) : exchangeTerm formalY formalA s t p ≠ 0 := by
  intro h
  have he := exchange_formula formalY formalA (formal_shares formalZ) t hm hd
  rw [h,zero_mul] at he
  have g : formalA ≠ 0 := embedY_ne (tilt_ne formalZ_ne)
  have f : 1+formalA ≠ 0 := by
    change 1+embedY LabelField (tiltPoly formalZ) ≠ 0
    rw [←map_one (embedY LabelField),← map_add]
    apply embedY_ne
    intro k
    have e := congrArg (eval formalZ) k
    simp [diagonal_tilt] at e
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero g f) (pow_ne_zero _ (varY_ne _)))
      (remaining_nonzero hd t p) he.symm

end D7.Zero
