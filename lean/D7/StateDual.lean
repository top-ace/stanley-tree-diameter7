import D7.StateEdgeData
import Mathlib.Algebra.DualNumber

/-!
# The infinitesimal two-colour palette

The element flow u e means u(1+e ε), where ε² = 0. Thus e is the
linear coefficient divided by the constant. Positive rational values
of x and y make every normalizing factor nonzero.
-/

noncomputable section
namespace D7.State
open D7.Cuts D7.Edges

abbrev Jet := DualNumber ℚ

def flow (u e : ℚ) : Jet := ⟨u,u*e⟩

lemma flow_fst (u e : ℚ) : (flow u e).fst = u := rfl
lemma flow_snd (u e : ℚ) : (flow u e).snd = u*e := rfl

lemma flow_one : flow 1 0 = 1 := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [flow_snd,mul_zero,TrivSqZeroExt.snd_one]

lemma flow_mul (u v e f : ℚ) :
    flow u e * flow v f = flow (u*v) (e+f) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [DualNumber.snd_mul,flow_fst,flow_fst,flow_snd,flow_snd,flow_snd]
  ring

lemma flow_add (u m e f : ℚ) (h : 1+m ≠ 0) :
    flow u e + flow (m*u) (e+f) = flow ((1+m)*u) (e+m/(1+m)*f) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add,flow_fst,flow_fst,flow_fst]
    ring
  rw [TrivSqZeroExt.snd_add,flow_snd,flow_snd,flow_snd]
  field_simp
  ring

lemma flow_inj {u v e f : ℚ} (hu : 0 < u) (h : flow u e = flow v f) : e = f := by
  have he := congrArg TrivSqZeroExt.fst h
  change u = v at he
  subst v
  exact mul_left_cancel₀ hu.ne' (congrArg TrivSqZeroExt.snd h)

variable (x y : ℚ)

def twoVertex : Fin 2 → Jet := ![flow y 0,flow x 0]
def twoExtra : Fin 2 → Jet := ![1-flow y 0,flow (x*y) 1 - flow x 0]

def twoInput (s : Table) := entry (twoVertex x y) (twoExtra x y) s
def twoOutput (s : Table) := push (twoVertex x y) (twoExtra x y) (twoInput x y s)

lemma output_zero (s : Table) :
    twoOutput x y s 0 = twoInput x y s 0 + flow x 0 * twoInput x y s 1 := by
  simp [twoOutput,push,twoVertex,twoExtra,Fin.sum_univ_two]
  ring

lemma output_one (s : Table) :
    twoOutput x y s 1 = flow y 0 * twoInput x y s 0 + flow (x*y) 1 * twoInput x y s 1 := by
  simp [twoOutput,push,twoVertex,twoExtra,Fin.sum_univ_two]
  ring

def carries (s : Table) (d : ℕ) (e f : ℚ) : Prop :=
  ∃ u : ℚ, 0 < u ∧ twoInput x y s 0 = flow u e ∧ twoInput x y s 1 = flow (y^d*u) (e+f)

def transmits (s : Table) (d : ℕ) (h : ℚ) : Prop :=
  ∃ u : ℚ, 0 < u ∧ twoOutput x y s 0 = flow u h ∧
    twoOutput x y s 1 = flow (y*u) (h+chance x y d)

lemma propagate (hx : 0 < x) (hy : 0 < y) {s : Table} {d : ℕ} {e f : ℚ}
    (h : carries x y s d e f) :
    transmits x y s d (e+chance x y d*f) := by
  obtain ⟨u,hu,h₀,h₁⟩ := h
  have hp : 0 < 1+x*y^d := by positivity
  refine ⟨(1+x*y^d)*u,by positivity,?_,?_⟩
  · rw [output_zero,h₀,h₁,flow_mul,zero_add,←mul_assoc,flow_add _ _ _ _ hp.ne',chance]
  rw [output_one,h₀,h₁,flow_mul,flow_mul,zero_add,
    show x*y*(y^d*u)=x*y^d*(y*u) by ring,
    show (1:ℚ)+(e+f) = e+(f+1) by ring,flow_add _ _ _ _ hp.ne',chance]
  congr 1 <;> ring

lemma closing (hx : 0 < x) (hy : 0 < y) {s t : Table} {d k : ℕ} {e f h : ℚ}
    (hs : carries x y s d e f) (ht : transmits x y t k h) :
    ∃ u : ℚ, 0 < u ∧
      evaluate (twoVertex x y) (twoExtra x y) (data (graft s t)) =
        flow u ((e + chance x y d * f) + h + chance x y d * chance x y k) := by
  obtain ⟨u,hu,s₀,s₁⟩ := hs
  obtain ⟨v,hv,t₀,t₁⟩ := ht
  have hp : 0 < 1+x*y^d := by positivity
  refine ⟨(1+x*y^d)*(y*u*v),by positivity,?_⟩
  rw [evaluate_data,Fin.sum_univ_two,entry_graft,entry_graft]
  change flow y 0 * (twoInput x y s 0 * twoOutput x y t 0) +
    flow x 0 * (twoInput x y s 1 * twoOutput x y t 1) = _
  rw [s₀,s₁,t₀,t₁,flow_mul,flow_mul,flow_mul,flow_mul,zero_add,zero_add,
    show y*(u*v) = y*u*v by ring,
    show x*(y^d*u*(y*v)) = x*y^d*(y*u*v) by ring,
    show e+f+(h+chance x y k) = (e+h)+(f+chance x y k) by ring,
    flow_add _ _ _ _ hp.ne']
  unfold chance
  congr 1
  ring

end D7.State

