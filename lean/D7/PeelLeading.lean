import D7.PeelPositive

/-!
# Constant coefficients after removing the forced powers of t

An ordinary parent sees a deleted zero child as isolated terminals.
An extra-colour parent sees the star polynomial of that child minus the
polynomial of all its isolated vertices. These identities distinguish
the two corrections at a unique zero edge.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Cuts D7.Trunk D7.Palette

def start : R →+* ℚ := evalRingHom 0

@[simp] lemma start_X : start X = 0 := eval_X
@[simp] lemma start_C (a : ℚ) : start (C a) = a := eval_C

variable {ι : Type} [Fintype ι] (w : ι → ℚ)

lemma start_trace (W : Option ι → R) :
    start (traceW w W) = ∑ i, w i * start (W (some i)) := by
  simp [traceW]

lemma start_term_some (u : Trunk.Star) (i : ι) :
    start (termW w u (some i)) = if u = 0 then 1 else (∑ j, w j) - w i := by
  by_cases hu : u=0 <;> simp [termW,hu,leafW,stepW,start_trace]

lemma start_term_none (u : Trunk.Star) :
    start (termW w u none) = if u = 0 then 0 else ∑ j, w j := by
  by_cases hu : u=0 <;> simp [termW,hu,leafW,stepW,start_trace]

lemma start_limb_some (b : Limb) (i : ι) :
    start (limbW w b (some i)) = ((∑ j, w j) - w i)^(row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [limbW,row]
  | cons u b ih =>
    rw [limbW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_term_some,← limbW,ih]
    by_cases hu : u = 0 <;> simp [hu,row,pow_succ,mul_comm]

lemma start_limb_none {b : Limb} (hb : label b = 0) :
    start (limbW w b none) = (∑ j, w j)^(row b).card := by
  induction b using Multiset.induction_on with
  | empty => simp [limbW,row]
  | cons u b ih =>
    have hu : u ≠ 0 := by
      rintro rfl
      simp [label] at hb
    have hb' : label b = 0 := by simpa [label,hu,Ne.symm hu] using hb
    rw [limbW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_term_none,← limbW,ih hb']
    simp [hu,row,pow_succ,mul_comm]

lemma start_limb_trace (b : Limb) :
    start (traceW w (limbW w b)) = probe w (U (childStar (row b).card)) := by
  rw [start_trace, open_child_probe]
  simp only [start_limb_some]

lemma start_branch_some (b : Limb) (i : ι) :
    start (branchW w b (some i)) =
      if label b = 0 then (∑ j, w j)^(row b).card
      else State.push w (-w) (State.entry w (-w) (childStar (row b).card)) i := by
  by_cases hb : b=0
  · subst b
    simp [branchW,leafW,label,row]
  by_cases hl : label b=0
  · simp [branchW,hb,hl,qa,start_limb_none w hl]
  simp [branchW,hb,hl,stepW,start_trace,start_limb_some,State.push,
    open_child_entry,sub_eq_add_neg]

lemma start_branch_none {b : Limb} (hb : b ≠ 0) :
    start (branchW w b none) =
      probe w (if label b = 0 then correction (row b).card else U (childStar (row b).card)) := by
  by_cases hl : label b=0
  · simp [branchW,hb,hl,start_limb_trace,start_limb_none w hl,correction,probe_one]
  simp [branchW,hb,hl,stepW,start_limb_trace]

lemma extras_step (b : Limb) (s : Trunk.Side) :
    extras (b ::ₘ s) = (if label b=0 then x₁^(row b).card else 1) * extras s := by
  rw [extras,extras,widths_cons]
  by_cases hb : b = 0
  · subst b
    simp [label,row]
  by_cases hl : label b = 0 <;> simp [hb,hl,pow_add]

lemma start_side_some (s : Trunk.Side) (i : ι) :
    start (sideW w s (some i)) = probe w (extras s) * State.entry w (-w) (rootTable s) i := by
  induction s using Multiset.induction_on with
  | empty =>
    have h : rootTable 0 = leaf := limb_nil
    simp [sideW,h,State.entry_leaf,extras,widths,zeroRows,children]
  | cons b s ih =>
    rw [sideW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_branch_some,← sideW,ih,
        entry_step,extras_step,map_mul]
    by_cases hl : label b = 0 <;> simp [hl,probe_one] <;> ring

lemma start_side_none {s : Trunk.Side} (hs : leaves s = 0) :
    start (sideW w s none) = probe w (withoutRoot s * zeroProduct s) := by
  induction s using Multiset.induction_on with
  | empty => simp [sideW,withoutRoot,posStars,zeroProduct,widths,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by
      rintro rfl
      simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    rw [sideW,Multiset.map_cons,Multiset.prod_cons,map_mul,start_branch_none w hb,← sideW,
        ih hs',deleted_step]
    by_cases hl : label b = 0 <;> simp [zeroProduct,widths_cons,hb,hl] <;> ring

lemma start_side_trace (s : Trunk.Side) :
    start (traceW w (sideW w s)) = probe w (extras s * withRoot s) := by
  rw [start_trace, map_mul, withRoot, close_probe w (open_root w s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [start_side_some]
  ring

end D7.Zero
