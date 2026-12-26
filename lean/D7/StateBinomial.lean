import D7.StatePacket

/-!
# A two-variable polynomial for the positive row multiset

Fix the second sample at b = -1, avoiding every nonnegative label.
The equation is still valid on the infinite grid a > 0, y > 1.
The two independent variables in the polynomial are a and y.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def binomial (p : Tag) : Bi :=
  C (terminalPolynomial p.2) - C (C (residue (-1) p.2))*X^p.1

def bivariate (l : Multiset Tag) : Bi := (l.map binomial).prod

lemma negative_sample (c : Row) : residue (-1) c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  linarith [Nat.cast_nonneg (α:=ℚ) i]

lemma binomial_eval (p : Tag) (a y : ℚ) :
    atPair a y (binomial p) = packetValue a (-1) y p := by
  have h (q : Uni) : atPair a y (C q) = eval a q := eval₂_C _ _
  have e : atPair a y X = y := eval₂_X _ _
  rw [binomial,_root_.map_sub,h,_root_.map_mul,_root_.map_pow,e,h,terminal_eval,
    eval_C,packetValue,mul_comm]

lemma bivariate_eval (l : Multiset Tag) (a y : ℚ) :
    atPair a y (bivariate l) = packetProduct a (-1) y l := by
  simp [bivariate,map_multiset_prod,Multiset.map_map,binomial_eval,packetProduct]

lemma positive_ext {p q : Bi}
    (h : ∀ a y : ℚ, 0 < a → 1 < y → atPair a y p = atPair a y q) : p = q := by
  ext i : 2
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro a ha
  have he : p.map (evalRingHom a) = q.map (evalRingHom a) := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (1:ℚ)).mono
    intro y hy
    change eval y _ = eval y _
    rw [eval_map,eval_map]
    exact h a y ha hy
  change evalRingHom a _ = evalRingHom a _
  rw [←coeff_map,←coeff_map,he]

theorem bivariate_eq {s t u w : Side} (m : Match s t u w) (h : bothLit s t) :
    bivariate (packet s + packet t) = bivariate (packet u + packet w) := by
  apply positive_ext
  intro a y ha hy
  rw [bivariate_eval,bivariate_eval]
  exact packet_product_eq m h _ _ _ (zero_lt_one.trans hy).ne' hy.ne' (by linarith)

lemma binomial_nonzero {p : Tag} (hp : 0 < p.1) : binomial p ≠ 0 := by
  intro e
  have h := congrArg (atPair (-1) 0) e
  rw [binomial_eval,map_zero,packetValue,zero_pow hp.ne',zero_mul,sub_zero] at h
  exact negative_sample p.2 h

def specialPoint (ζ : Closure) : Bi →+* Closure :=
  eval₂RingHom ((algebraMap ℚ Closure).comp (evalRingHom (-1))) ζ

lemma point_const (ζ : Closure) (p : Uni) :
    specialPoint ζ (C p) = algebraMap ℚ Closure (eval (-1) p) := eval₂_C _ _

lemma binomial_root (p : Tag) (ζ : Closure) :
    specialPoint ζ (binomial p) = 0 ↔ ζ^p.1 = 1 := by
  have hx : specialPoint ζ X = ζ := eval₂_X _ _
  have hn := (_root_.map_ne_zero (algebraMap ℚ Closure)).mpr (negative_sample p.2)
  rw [binomial,_root_.map_sub,point_const,_root_.map_mul,_root_.map_pow,hx,point_const,
    terminal_eval,eval_C,sub_eq_zero]
  exact ⟨fun e => mul_left_cancel₀ hn (e.symm.trans (mul_one _).symm),
    fun e => by rw [e,mul_one]⟩

end D7.State

