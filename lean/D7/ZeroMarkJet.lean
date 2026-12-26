import D7.ZeroIncRecover
import Mathlib.Algebra.DualNumber

/-!
# First-order arithmetic for weighted incidences

The ordinary first-order term is split into a contribution depending
only on the zero forest and a marked contribution. The marked part
tracks the change of a factor at a selected zero vertex. All product
identities remain valid at zero constant terms.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk DualNumber

variable {K : Type} [Field K]

def pin : K →+* DualNumber K := TrivSqZeroExt.inlHom _ _
def increment (x : K) : DualNumber K := ⟨1,x⟩

@[simp] lemma pin_fst (a : K) : (pin a).fst = a := rfl
@[simp] lemma pin_snd (a : K) : (pin a).snd = 0 := rfl
@[simp] lemma increment_fst (a : K) : (increment a).fst = 1 := rfl
@[simp] lemma increment_snd (a : K) : (increment a).snd = a := rfl

@[simp] lemma increment_zero : increment (0:K) = 1 := rfl

lemma increment_add (a b : K) : increment (a+b) = increment a * increment b := by
  apply TrivSqZeroExt.ext <;> simp [add_comm]

lemma increment_unit (a : K) : IsUnit (increment a) := by
  apply isUnit_of_dvd_one
  refine ⟨increment (-a),?_⟩
  rw [← increment_add,add_neg_cancel,increment_zero]

lemma increment_eps (a : K) : 1 + eps * pin a = increment a := by
  apply TrivSqZeroExt.ext <;> simp

structure Expansion (δ : K) (x base marked : DualNumber K) : Prop where
  main : x.fst = base.fst
  constant : base.fst = marked.fst
  slope : x.snd = base.snd + δ * marked.snd

variable {δ : K} {x y b c u v : DualNumber K}

lemma fixed_expansion (δ a : K) : Expansion δ (pin a) (pin a) (pin a) :=
  ⟨rfl,rfl,by simp⟩

lemma eps_expansion (δ : K) : Expansion δ eps eps 0 :=
  ⟨rfl,rfl,by simp⟩

lemma shift_expansion (δ a : K) : Expansion δ (increment (δ*a)) 1 (increment a) :=
  ⟨rfl,rfl,by simp⟩

lemma one_expansion (δ : K) : Expansion δ 1 1 1 := ⟨rfl,rfl,by simp⟩

lemma Expansion.add (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x+y) (b+c) (u+v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp [hx.slope,hy.slope]
    ring

lemma Expansion.sub (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x-y) (b-c) (u-v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp [hx.slope,hy.slope]
    ring

lemma Expansion.mul (hx : Expansion δ x b u) (hy : Expansion δ y c v) :
    Expansion δ (x*y) (b*c) (u*v) := by
  constructor
  · simp [hx.main,hy.main]
  · simp [hx.constant,hy.constant]
  · simp only [DualNumber.snd_mul,hx.main,hy.main,hx.constant,hy.constant,hx.slope,hy.slope]
    ring

lemma Expansion.pow (hx : Expansion δ x b u) (n : ℕ) :
    Expansion δ (x^n) (b^n) (u^n) := by
  induction n with
  | zero => simpa using one_expansion δ
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul hx

lemma Expansion.prod {α : Type} {f g h : α → DualNumber K}
    (hp : ∀ i, Expansion δ (f i) (g i) (h i)) (s : Multiset α) :
    Expansion δ (s.map f).prod (s.map g).prod (s.map h).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using one_expansion δ
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact (hp a).mul ih

lemma read_mark {x' b' u' : DualNumber K} (h : Expansion δ x b u)
    (k : Expansion δ x' b' u') (hn : δ ≠ 0) (he : x = x') (hb : b = b') : u = u' := by
  subst x'
  subst b'
  apply TrivSqZeroExt.ext
  · exact h.constant.symm.trans k.constant
  exact mul_left_cancel₀ hn (add_left_cancel (h.slope.symm.trans k.slope))

def jetCore (y z a : K) (s t : Trunk.Side) : DualNumber K :=
  State.scaledCore (n:=2) eps eps (pin y) (pin z) ((1+eps)*pin a) s t

open Polynomial in
/-- First specialize into a polynomial ring, then evaluate on the dual
numbers. No integral-domain property of the latter is needed. -/
lemma jet_core_eq {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    {y z a : K} (h : y+a=z*(1+a)) : jetCore y z a s t = jetCore y z a u v := by
  have e := m.core (X : Polynomial K) X (C y) (C z) ((1+X)*C a) (by
    have he := congrArg (C : K →+* Polynomial K) h
    simp only [map_add,map_mul,map_one] at he
    linear_combination (1+X)*he)
  have k := congrArg (eval₂RingHom pin eps) e
  rw [State.map_scaledCore _ _ _ _ _ _ (n:=2) s t,
    State.map_scaledCore _ _ _ _ _ _ (n:=2) u v] at k
  simp only [map_mul,map_add,map_one,coe_eval₂RingHom,eval₂_C,eval₂_X] at k
  exact k

end D7.Zero
