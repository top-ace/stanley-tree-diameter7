import D7.PeelLayers

/-!
# Reconstruction from the actual ordinary cut table

The two zero-edge placements use the centre-centre edge and a
centre-child edge respectively. In the second presentation the first
recorded side always carries the zero centre, independently of the
orientation of the entire tree.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.Palette

def NoZeroEdge (s t : Trunk.Side) : Prop :=
  (leaves s ≠ 0 ∧ leaves t ≠ 0) ∨
  (leaves s = 0 ∧ widths s = 0 ∧ leaves t ≠ 0) ∨
  (leaves t = 0 ∧ widths t = 0 ∧ leaves s ≠ 0)

inductive Placement where
  | central (s t : Trunk.Side)
  | lateral (s t : Trunk.Side) (p : ℕ)

inductive OneZeroEdge : Trunk.Side → Trunk.Side → Placement → Prop where
  | central {s t : Trunk.Side} (hs : leaves s = 0) (ht : leaves t = 0)
      (hm : widths s = 0) (hn : widths t = 0) : OneZeroEdge s t (.central s t)
  | left {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0) (hm : widths s = {p})
      (ht : leaves t ≠ 0) : OneZeroEdge s t (.lateral s t p)
  | right {s t : Trunk.Side} {p : ℕ} (hs : leaves s = 0) (hm : widths s = {p})
      (ht : leaves t ≠ 0) : OneZeroEdge t s (.lateral s t p)

def isolates : Placement → Weights
  | .central _ _ => 0
  | .lateral _ t _ => widths t

def endpoints : Placement → Weights
  | .central s t => {degree s,degree t}
  | .lateral s _ p => {degree s,p}

def coreCut : Placement → PolyU
  | .central s t => centreEdge s t
  | .lateral s t p => childEdge s t p

def edgeOutput (e : Placement) : PolyU := x₁^(isolates e).sum * coreCut e

variable {s t u v : Trunk.Side} {e f : Placement}

lemma free_layer (h : NoZeroEdge s t) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    (test w s t).coeff (positiveCount s t) = probe w (positiveForest s t) := by
  rcases h with ⟨hs,ht⟩|⟨hs,hm,ht⟩|⟨ht,hn,hs⟩
  · exact both_positive w hs ht
  · exact one_zero w hs hm ht
  rw [test_swap,positive_count_swap,one_zero w ht hn hs]
  simp [positiveForest,hs,ht]

lemma single_layer (h : OneZeroEdge s t e) {ι : Type} [Fintype ι] (w : ι → ℚ) :
    (test w s t).coeff (positiveCount s t + 1) = probe w (edgeOutput e) := by
  cases h with
  | central hs ht hm hn =>
    rw [centres_layer w hs ht hm hn]
    simp [edgeOutput,isolates,coreCut]
  | left hs hm ht => exact child_layer w hs hm ht
  | right hs hm ht =>
    rw [test_swap, positive_count_swap]
    exact child_layer w hs hm ht

/-- No zero edges: the positive induced forest polynomial, including
its singleton components, is recovered in the original variables. -/
theorem positive_recover (m : Trunk.Match s t u v) (h : NoZeroEdge s t)
    (h' : NoZeroEdge u v) : positiveForest s t = positiveForest u v := by
  apply separates
  intro ι _ w
  rw [← free_layer h, ← free_layer h', test_equal w m, positive_count_eq m]

/-- In the one-edge case the whole product, including isolated positive
vertices left behind by zero isolates, is recovered without knowing r. -/
theorem edge_output_eq (m : Trunk.Match s t u v) (h : OneZeroEdge s t e)
    (h' : OneZeroEdge u v f) : edgeOutput e = edgeOutput f := by
  apply separates
  intro ι _ w
  rw [← single_layer h, ← single_layer h', test_equal w m, positive_count_eq m]

/-- Cancelling the common power of x₁ recovers the exact central
correction once the total weight of the zero isolates is known. -/
theorem edge_recover (m : Trunk.Match s t u v) (h : OneZeroEdge s t e)
    (h' : OneZeroEdge u v f) (hr : (isolates e).sum = (isolates f).sum) :
    coreCut e = coreCut f := by
  have eq := edge_output_eq m h h'
  rw [edgeOutput, edgeOutput, hr] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 1)) eq

end D7.Zero
