import D7.ZeroFiber

/-!
# The weighted substitution for removing zero vertices

Give an ordinary colour i weight t wᵢ and transfer coefficient −t wᵢ.
One extra colour has weight 1−t ∑ wᵢ and coefficient −1. On a component
of size j this realizes tʲ xⱼ + (−1)^(j−1)(1−t x₁) at the signed moment
xⱼ of the ordinary colours. All subsequent computations are polynomial.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def qa : Option ι → R
  | none => 1 - X * C (∑ i, w i)
  | some i => X * C (w i)

omit [Fintype ι] in
def qr : Option ι → R
  | none => -1
  | some i => -(X * C (w i))

def traceW (W : Option ι → R) : R := ∑ i, C (w i) * W (some i)

def stepW (W : Option ι → R) : Option ι → R
  | none => traceW w W
  | some i => traceW w W - C (w i) * W (some i)

def tableW (u : Table) := State.entry (qa w) (qr w) u

def sendW (u : Table) := State.push (qa w) (qr w) (tableW w u)

def test (s t : Trunk.Side) : R :=
  State.evaluate (qa w) (qr w) (cutTable (n:=2) s t)

lemma test_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v) : test w s t = test w u v :=
  congrArg (State.evaluate (qa w) (qr w)) m.cuts

lemma probe_x (n : ℕ) : probe w (MvPolynomial.X n) = sign n * moment w n := by
  simp [probe]

lemma trace_constant : traceW w (fun _ => 1) = C (∑ i, w i) := by
  simp [traceW]

lemma trace_scale (p : R) (W : Option ι → R) :
    traceW w (fun i => p * W i) = p * traceW w W := by
  rw [traceW, traceW, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

lemma step_scale (p : R) (W : Option ι → R) (i : Option ι) :
    stepW w (fun j => p * W j) i = p * stepW w W i := by
  cases i <;> simp only [stepW, trace_scale]
  ring

lemma push_some (W : Option ι → R) (i : ι) :
    State.push (qa w) (qr w) W (some i) =
      X * stepW w W (some i) + qa w none * W none := by
  rw [State.push, Fintype.sum_option]
  simp only [qa, qr, stepW, traceW, mul_assoc, ← Finset.mul_sum]
  ring

lemma push_none (W : Option ι → R) :
    State.push (qa w) (qr w) W none =
      X * (traceW w W - C (∑ i, w i) * W none) := by
  rw [State.push, Fintype.sum_option]
  simp only [qa, qr, traceW, mul_assoc, ← Finset.mul_sum]
  ring

lemma push_positive (W : Option ι → R) (h : W none = 0) (i : Option ι) :
    State.push (qa w) (qr w) W i = X * stepW w W i := by
  cases i with
  | none => rw [push_none, h, mul_zero, sub_zero]; rfl
  | some i => rw [push_some, h, mul_zero, add_zero]

def leafW : Option ι → R
  | none => 0
  | some i => 1 - X * C (w i)

lemma send_leaf (i : Option ι) : sendW w leaf i = leafW w i := by
  have e : tableW w leaf = fun _ => 1 := funext fun i => State.entry_leaf _ _ _
  rw [sendW, e]
  cases i with
  | none => rw [push_none, trace_constant]; simp [leafW]
  | some i => rw [push_some, stepW, trace_constant, qa, leafW]; ring

lemma table_centre {n : ℕ} (s : Multiset (Edges.Shape n)) (i : Option ι) :
    tableW w (centre s) i = (s.map fun x => sendW w (rooted n x) i).prod :=
  State.entry_centre _ _ _ _

lemma star_entry (u : Trunk.Star) (i : Option ι) :
    tableW w (rooted 1 u) i = (leafW w i)^u.card := by
  change tableW w (centre (n:=0) u) i = _
  rw [table_centre (n:=0) w u]
  change (u.map fun _ => sendW w leaf i).prod = _
  rw [send_leaf, Multiset.map_const', Multiset.prod_replicate]

def termW (u : Trunk.Star) : Option ι → R :=
  if u = 0 then leafW w else stepW w (fun i => (leafW w i)^u.card)

lemma send_star (u : Trunk.Star) (i : Option ι) :
    sendW w (rooted 1 u) i = X^(if u = 0 then 0 else 1) * termW w u i := by
  by_cases hu : u = 0
  · subst u
    have e : rooted 1 (0 : Trunk.Star) = leaf := by
      change sprout (rooted 0) (Multiset.toList (0 : Multiset (Edges.Shape 0))) = leaf
      rw [Multiset.toList_zero]
      rfl
    rw [e]
    simp [send_leaf,termW]
  have e : tableW w (rooted 1 u) = fun j => (leafW w j)^u.card := funext (star_entry w u)
  have h0 : (leafW w none)^u.card = 0 := by
    rw [leafW, zero_pow (mt Multiset.card_eq_zero.mp hu)]
  rw [sendW, e, push_positive w _ h0]
  simp [termW, hu]

end D7.Zero
