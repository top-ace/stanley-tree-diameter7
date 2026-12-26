import D7.StateVanishing
import D7.StateObstruction

/-!
# The first variation in x at v = x

At x = ε with ε² = 0, write y and z as constants and
g as g₀(1+ε). The cut comparison extends to this ring directly:
the original leaf factor is a unit whenever 1+g₀ is nonzero.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def fixed (u : ℚ) : Jet := flow u 0
def tick : Jet := DualNumber.eps

lemma tick_fst : tick.fst = 0 := rfl
lemma tick_snd : tick.snd = 1 := rfl
lemma fixed_fst (a : ℚ) : (fixed a).fst = a := rfl
lemma fixed_snd (a : ℚ) : (fixed a).snd = 0 := mul_zero _
lemma fixed_one : fixed 1 = 1 := flow_one

lemma fixed_mul (a b : ℚ) : fixed a * fixed b = fixed (a*b) := by
  rw [fixed,fixed,flow_mul,zero_add,fixed]

lemma fixed_pow (a : ℚ) (i : ℕ) : fixed a ^ i = fixed (a^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,fixed_one]
  | succ i ih => rw [pow_succ,ih,fixed_mul,pow_succ]

lemma fixed_add (a b : ℚ) : fixed a + fixed b = fixed (a+b) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [TrivSqZeroExt.snd_add,fixed_snd,fixed_snd,fixed_snd,add_zero]

lemma tick_times (p : Jet) : tick * p = tick * fixed p.fst := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [DualNumber.snd_mul,DualNumber.snd_mul,tick_fst,zero_mul,zero_mul,fixed_fst]

lemma tick_increment {u : ℚ} (hu : u ≠ 0) (a : ℚ) (p : Jet) :
    flow u a + tick * p = flow u (a+p.fst/u) := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,tick_fst,zero_mul,add_zero,flow_fst,flow_fst]
  rw [TrivSqZeroExt.snd_add,DualNumber.snd_mul,tick_fst,tick_snd,flow_snd,flow_snd]
  field_simp
  ring

lemma flow_mix {u v : ℚ} (h : u+v ≠ 0) (a b : ℚ) :
    flow u a + flow v b = flow (u+v) ((u*a+v*b)/(u+v)) := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [TrivSqZeroExt.snd_add,flow_snd,flow_snd,flow_snd,mul_div_cancel₀ _ h]

lemma flow_prod {α : Type} (s : Multiset α) (f g : α → ℚ) :
    (s.map fun i => flow (f i) (g i)).prod =
      flow (s.map f).prod (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [flow_one]
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,ih,flow_mul,Multiset.map_cons,
      Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons]

lemma first_prod {α : Type} (s : Multiset α) (f : α → Jet) :
    (s.map f).prod.fst = (s.map fun i => (f i).fst).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,TrivSqZeroExt.fst_mul,ih,
      Multiset.map_cons,Multiset.prod_cons]

lemma flow_cancel {p q r : Jet} (hp : p.fst ≠ 0) (he : p*q=p*r) : q=r := by
  have e := congrArg TrivSqZeroExt.fst he
  rw [TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul] at e
  have he' := mul_left_cancel₀ hp e
  refine TrivSqZeroExt.ext he' ?_
  have h := congrArg TrivSqZeroExt.snd he
  rw [DualNumber.snd_mul,DualNumber.snd_mul,he'] at h
  exact mul_left_cancel₀ hp (add_right_cancel h)

def perturbed (y z g : ℚ) (s t : Side) :=
  scaledCore (n:=2) tick tick (fixed y) (fixed z) (flow g 1) s t

theorem perturbed_eq {s t u w : Side} (m : Match s t u w) (y z g : ℚ)
    (hg : 0 < g) (h : y+g = z*(1+g)) : perturbed y z g s t = perturbed y z g u w := by
  have he : fixed y * (1+tick) + flow g 1 = fixed z * (1+tick+flow g 1) := by
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_one,
        tick_fst,flow_fst,fixed_fst,add_zero,mul_one,h]
    simp only [TrivSqZeroExt.snd_add,DualNumber.snd_mul,TrivSqZeroExt.snd_one,
      fixed_snd,fixed_fst,tick_snd,flow_snd,zero_mul,mul_one,zero_add,add_zero,h]
  have e := congrArg (evaluate (vertex tick (fixed y) (flow g 1))
    (extra tick tick (fixed y) (flow g 1))) m.cuts
  have hc := leaves_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts
  rw [three_states _ _ _ _ _ he (n:=2) s t,three_states _ _ _ _ _ he (n:=2) u w,hc] at e
  refine flow_cancel ?_ e
  have hpow (p : Jet) (k : ℕ) : (p^k).fst = p.fst^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,TrivSqZeroExt.fst_mul,ih,pow_succ]
  rw [hpow,TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_one,tick_fst,flow_fst]
  positivity

end D7.State

