import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import D7.Partitions

/-!
# An initial term independent of the shift

Monomials are finitely supported exponent vectors. Lex on the order
dual reads indices from largest to smallest. The input is the collected
coefficient table after the change of variables b_i = 1 + y_i.
A slightly larger barrier exponent avoids a tie at the root index.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Initial

abbrev Mon := ℕᵒᵈ →₀ ℕ
abbrev Entry := ℕ × Mon
abbrev Series := Mon → ℚ

def expAt (m : Mon) (i : ℕ) := m (toDual i)
def bump (p : Entry) (r : ℕ) := p.2 + Finsupp.single (toDual p.1) r
def barrier (j : ℕ) (p : Entry) : Mon :=
  p.2.filter (fun i => p.1 < ofDual i) + Finsupp.single (toDual p.1) (2*j+2)

lemma lex_lt {u v : Mon} (k : ℕ)
    (eq : ∀ i : ℕ, k < i → expAt u i = expAt v i) (lt : expAt u k < expAt v k) :
    toLex u < toLex v := by
  apply Finsupp.Lex.lt_iff.mpr
  exact ⟨toDual k,fun i h => eq (ofDual i) h,lt⟩

lemma bump_exp (p : Entry) (r i : ℕ) :
    expAt (bump p r) i = expAt p.2 i + if p.1=i then r else 0 := by
  simp [expAt,bump,Finsupp.single_apply]

lemma barrier_exp (j : ℕ) (p : Entry) (i : ℕ) :
    expAt (barrier j p) i =
      (if p.1 < i then expAt p.2 i else 0) + if p.1=i then 2*j+2 else 0 := by
  by_cases h : p.1=i <;> by_cases e : p.1 < i <;> simp [barrier,expAt,Finsupp.filter_apply,h,e]

def mu (q : ℕ) : ℚ := (-1)^(q-1)*(q-1).factorial
def coeff (j r : ℕ) : ℚ :=
  ∑ q ∈ Finset.range (j+2), (Nat.stirlingSecond (j+1) q : ℚ) * mu q * q.choose r

lemma highest (j : ℕ) : coeff j (j+1) = (-1:ℚ)^j * j.factorial := by
  unfold coeff
  rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
  · simp [mu,Nat.stirlingSecond_self]
  · intro q hq ne
    rw [Finset.mem_range] at hq
    simp [Nat.choose_eq_zero_of_lt (by omega : q < j+1)]

lemma highest_ne (j : ℕ) : coeff j (j+1) ≠ 0 := by
  rw [highest]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

structure Input (j : ℕ) where
  terms : Finset Entry
  exists_term : terms.Nonempty
  coef : Entry → ℚ
  present : ∀ p ∈ terms, coef p ≠ 0
  bounded : ∀ p ∈ terms, ∀ i, expAt p.2 i ≤ j

variable {j : ℕ} (a : Input j)

def Preferred (p : Entry) : Prop :=
  p ∈ a.terms ∧ (∀ q ∈ a.terms, toLex (barrier j p) ≤ toLex (barrier j q)) ∧
    ∀ q ∈ a.terms, barrier j q = barrier j p → expAt q.2 q.1 ≤ expAt p.2 p.1

theorem choose_term : ∃ p, Preferred a p := by
  obtain ⟨r,hr,least⟩ := a.terms.exists_min_image (fun u => toLex (barrier j u)) a.exists_term
  let S := a.terms.filter (fun v => barrier j v = barrier j r)
  obtain ⟨p,hp,best⟩ := S.exists_max_image (fun u => expAt u.2 u.1)
    ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨mem,he⟩ := Finset.mem_filter.mp hp
  refine ⟨p,mem,?_,?_⟩
  · rw [he]
    exact least
  · intro q hq eq
    exact best q (Finset.mem_filter.mpr ⟨hq,eq.trans he⟩)

lemma before_barrier {p : Entry} (hp : p ∈ a.terms) :
    toLex (bump p (j+1)) < toLex (barrier j p) := by
  apply lex_lt p.1
  · intro i hi
    simp [bump_exp,barrier_exp,hi,hi.ne]
  · have le := a.bounded p hp p.1
    simp only [bump_exp,barrier_exp,lt_self_iff_false,ite_false,ite_true]
    omega

lemma unique_top {p : Entry} (hp : Preferred a p) {q : Entry} (hq : q ∈ a.terms)
    {r : ℕ} (hr : r ≤ j+1) (hit : bump q r = bump p (j+1)) : q=p ∧ r=j+1 := by
  have h := congrArg (fun x => expAt x p.1) hit
  change expAt (bump q r) p.1 = expAt (bump p (j+1)) p.1 at h
  rw [bump_exp,bump_exp,ite_eq_left rfl] at h
  have root : q.1=p.1 := by
    by_contra ne
    rw [ite_eq_right ne] at h
    have := a.bounded q hq p.1
    omega
  have same : barrier j q = barrier j p := by
    ext u
    let i := ofDual u
    change expAt (barrier j q) i = expAt (barrier j p) i
    rw [barrier_exp,barrier_exp,root]
    by_cases hpi : p.1 < i
    · have hv : expAt (bump q r) i = expAt (bump p (j+1)) i := by rw [hit]
      simp only [bump_exp,root,ite_eq_right hpi.ne,add_zero] at hv
      rw [hv]
    · simp [hpi]
  have he := hp.2.2 _ hq same
  rw [root] at he
  rw [ite_eq_left root] at h
  have rr : r=j+1 := by omega
  unfold bump at hit
  rw [root,rr] at hit
  exact ⟨Prod.ext root (add_right_cancel hit),rr⟩

def base (m : Mon) : ℚ :=
  ∑ p ∈ a.terms, ∑ r ∈ Finset.range (j+2),
    if bump p r = m then a.coef p * coeff j r else 0

lemma witness {p : Entry} (hp : Preferred a p) :
    base a (bump p (j+1)) = a.coef p * coeff j (j+1) := by
  unfold base
  rw [Finset.sum_eq_single_of_mem p hp.1]
  · rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
    · simp
    · intro r hr ne
      rw [Finset.mem_range] at hr
      exact ite_eq_right (fun hit => ne (unique_top a hp hp.1 (by omega) hit).2)
  · intro q hq ne
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    exact ite_eq_right (fun hit => ne (unique_top a hp hq (by omega) hit).1)

end D7.Initial
