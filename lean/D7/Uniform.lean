import D7.TwoRadii
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Uniform profiles

For the orders three and four that survive the first bounds, write
d = m - h. Then 0 < 2d < m. The first two powers of a primitive root
give two different, uncancelled radii in the cross equation. This
proves the uniform-side implication without a choice of test points
as part of its hypotheses.
-/

open Complex
namespace D7.Uniform

lemma different {m : ℕ} (hm : 4 ≤ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hz : normSq ζ = 1) : normSq (ζ-1) ≠ normSq (ζ^2-1) := by
  intro he
  rw [show ζ^2-1=(ζ-1)*(ζ+1) by ring, map_mul] at he
  have hne : normSq (ζ-1) ≠ 0 :=
    (normSq_pos.mpr (sub_ne_zero.mpr (hζ.ne_one (by omega)))).ne'
  have hp : normSq (ζ+1)=1 := mul_left_cancel₀ hne (he.symm.trans (mul_one _).symm)
  have hy := mul_conj (ζ+1)
  rw [map_add,map_one,hp,ofReal_one] at hy
  have hx := mul_conj ζ
  rw [hz,ofReal_one] at hx
  have hu : ζ^2+ζ+1=0 := by linear_combination ζ*hy - (ζ+1)*hx
  apply hζ.pow_ne_one_of_pos_of_lt (l:=3) (by decide) (by omega)
  linear_combination (ζ-1)*hu

variable {I : Type} [Fintype I]

def cross {m d : ℕ} (p : ℝ) (t : I → ℝ) (Z : ℂ → ℂ) : Prop :=
  ∀ w : ℂ, ((w+p)^d-(p:ℂ)^d) * ((∏ i, (w+(t i:ℂ))) - ∏ i, (t i:ℂ)) =
    ((w+p)^m-(p:ℂ)^m)* Z w

lemma at_shift {m d : ℕ} {p : ℝ} (hp : 0<p) {t : I → ℝ} {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=d) p t Z) {z : ℂ} (hm : z^m=1) (hd : z^d≠1)
    (hn : normSq z = 1) (hz : z ≠ 1) :
    normSq (p*(z-1)+p) = p^2 ∧ (p:ℂ)*(z-1) ≠ 0 ∧
    ∏ i, ((p:ℂ)*(z-1)+(t i:ℂ)) = ∏ i, (t i:ℂ) := by
  have hp' := ofReal_ne_zero.mpr hp.ne'
  have eq : p*(z-1)+p = (p:ℂ)*z := by ring
  refine ⟨?_,mul_ne_zero hp' (sub_ne_zero.mpr hz),?_⟩
  · rw [eq,map_mul,hn,mul_one,normSq_ofReal,pow_two]
  have e := hc (p*(z-1))
  rw [eq,mul_pow,mul_pow,hm,mul_one,sub_self,zero_mul] at e
  have hne : (p:ℂ)^d * z^d - (p:ℂ)^d ≠ 0 := by
    rw [←mul_sub_one]
    exact mul_ne_zero (pow_ne_zero d hp') (sub_ne_zero.mpr hd)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hne)

theorem collapse {m d : ℕ} (hm : 4≤m) (hd : 0<d) (hs : 2*d<m)
    {p : ℝ} (hp : 0<p) {t : I → ℝ} (ht : ∀ i, 0<t i) {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=d) p t Z) : ∀ i, t i=p := by
  have h0 : m≠0 := by omega
  let ζ := exp (2 * Real.pi * Complex.I / (m:ℂ))
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_exp m h0
  have hn : normSq ζ=1 := by
    rw [normSq_eq_norm_sq,norm_eq_one_of_pow_eq_one hζ.pow_eq_one h0,one_pow]
  have nd := hζ.pow_ne_one_of_pos_of_lt (l:=d) hd.ne' (by omega)
  obtain ⟨hw,wn,ew⟩ := at_shift hp hc hζ.pow_eq_one nd hn (hζ.ne_one (by omega))
  have nd' : (ζ^2)^d ≠ 1 := by
    rw [←pow_mul]
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) hs
  have he : (ζ^2)^m=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  obtain ⟨hz,zn,ez⟩ := at_shift hp hc he nd' (by rw [map_pow,hn,one_pow])
    (hζ.pow_ne_one_of_pos_of_lt (by decide) (by omega))
  apply D7.Radii.uniform t hp ht hw hz wn zn _ ew ez
  rw [map_mul,map_mul]
  intro heq
  exact different hm hζ hn (mul_left_cancel₀
    (normSq_pos.mpr (ofReal_ne_zero.mpr hp.ne')).ne' heq)

theorem low_orders {m h : ℕ} (hh : h=3 ∨ h=4) (hm : h<m) (hl : m≤2*h-1)
    {p : ℝ} (hp : 0<p) {t : I → ℝ} (ht : ∀ i, 0<t i) {Z : ℂ → ℂ}
    (hc : cross (m:=m) (d:=m-h) p t Z) : ∀ i, t i=p :=
  collapse (by omega) (by omega) (by omega) hp ht hc

end D7.Uniform
