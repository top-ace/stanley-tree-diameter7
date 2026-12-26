import D7.PeelWeight

/-!
# Exact t factors below a centre

Each positive vertex supplies one factor. When a centre takes the extra
colour, every zero child supplies one further factor. The coefficients
after removing these factors are computed in the next module.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

def limbW (b : Limb) (i : Option ι) : R := (b.map fun u => termW w u i).prod

lemma row_card (b : Limb) :
    (b.map fun u => if u = 0 then 0 else 1).sum = (row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [row]
  | cons u b ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : u=0 <;> simp [row,h,add_comm]

lemma limb_entry (b : Limb) :
    tableW w (rooted 2 b) = fun i => X^(row b).card * limbW w b i := by
  funext i
  change tableW w (centre (n:=1) b) i = _
  rw [table_centre (n:=1) w b]
  change (b.map fun u : Trunk.Star => sendW w (rooted 1 u) i).prod = _
  have e : (fun u : Trunk.Star => sendW w (rooted 1 u) i) =
      fun u => X^(if u = 0 then 0 else 1) * termW w u i := funext fun u => send_star w u i
  rw [e,Multiset.prod_map_mul, State.product_powers, row_card]
  rfl

lemma limb_vanish {b : Limb} (h : label b ≠ 0) : limbW w b none = 0 := by
  have hm : (0 : Trunk.Star) ∈ b := Multiset.count_pos.mp (Nat.pos_of_ne_zero h)
  apply Multiset.prod_eq_zero_iff.mpr
  exact Multiset.mem_map.mpr ⟨0, hm, by simp [termW, leafW]⟩

def childCost (b : Limb) := (row b).card + if label b = 0 then 0 else 1

def zeroChild (b : Limb) := if b ≠ 0 ∧ label b = 0 then 1 else 0

def belowCost (s : Trunk.Side) := (s.map childCost).sum

def branchW (b : Limb) : Option ι → R :=
  if b = 0 then leafW w
  else if label b = 0 then
    fun i => match i with
      | some j => X * stepW w (limbW w b) (some j) + qa w none * limbW w b none
      | none => traceW w (limbW w b) - C (∑ j, w j) * limbW w b none
  else stepW w (limbW w b)

def sideW (s : Trunk.Side) (i : Option ι) : R := (s.map fun b => branchW w b i).prod

lemma limb_nil : rooted 2 (0 : Limb) = leaf := by
  change sprout (rooted 1) (Multiset.toList (0 : Multiset (Edges.Shape 1))) = leaf
  rw [Multiset.toList_zero]
  rfl

lemma send_limb_some (b : Limb) (i : ι) :
    sendW w (rooted 2 b) (some i) = X^(childCost b) * branchW w b (some i) := by
  by_cases hb : b = 0
  · subst b
    rw [limb_nil, send_leaf]
    simp [childCost, row, label, branchW]
  rw [sendW, limb_entry, push_some, step_scale]
  by_cases hl : label b = 0
  · simp only [branchW, childCost, hb, hl, ite_true, ite_false, add_zero]
    ring
  · simp only [branchW, childCost, hb, hl, ite_false, limb_vanish w hl, pow_succ]
    ring

lemma send_limb_none (b : Limb) :
    sendW w (rooted 2 b) none = X^(childCost b + zeroChild b) * branchW w b none := by
  by_cases hb : b = 0
  · subst b
    rw [limb_nil, send_leaf]
    simp [branchW, leafW]
  rw [sendW, limb_entry, push_none, trace_scale]
  by_cases hl : label b = 0
  · simp [branchW, childCost, zeroChild, hb, hl, pow_succ]
    ring
  · simp [branchW, childCost, zeroChild, hb, hl, stepW, limb_vanish w hl, pow_succ]
    ring

lemma count_zeroChild (s : Trunk.Side) : (s.map zeroChild).sum = (widths s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [widths,zeroRows,children]
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, widths_cons]
    unfold zeroChild
    split <;> simp [add_comm]

lemma centre_some (s : Trunk.Side) (i : ι) :
    tableW w (centre (n:=2) s) (some i) = X^(belowCost s) * sideW w s (some i) := by
  rw [table_centre (n:=2) w s]
  change (s.map fun b : Limb => sendW w (rooted 2 b) (some i)).prod = _
  have e : (fun b : Limb => sendW w (rooted 2 b) (some i)) =
      fun b => X^(childCost b) * branchW w b (some i) := funext fun b => send_limb_some w b i
  rw [e,Multiset.prod_map_mul, State.product_powers]
  rfl

lemma centre_none (s : Trunk.Side) :
    tableW w (centre (n:=2) s) none =
    X^(belowCost s + (widths s).card) * sideW w s none := by
  rw [table_centre (n:=2) w s]
  change (s.map fun b : Limb => sendW w (rooted 2 b) none).prod = _
  have e : (fun b : Limb => sendW w (rooted 2 b) none) =
      fun b => X^(childCost b + zeroChild b) * branchW w b none := funext (send_limb_none w)
  rw [e,Multiset.prod_map_mul, State.product_powers, Multiset.sum_map_add,count_zeroChild]
  rfl

lemma centre_vanish {s : Trunk.Side} (h : leaves s ≠ 0) : sideW w s none = 0 := by
  have hm : (0 : Limb) ∈ s := Multiset.count_pos.mp (Nat.pos_of_ne_zero h)
  apply Multiset.prod_eq_zero_iff.mpr
  exact Multiset.mem_map.mpr ⟨0, hm, by simp [branchW, leafW]⟩

end D7.Zero
