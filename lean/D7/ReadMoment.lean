import D7.TopForms

/-!
# The large positive-branch multiplicity test

Use the normalized forms of the highest homogeneous part. Every line
with V_c zero and U_c equal to the parameter retains the prescribed
factor. A point with rational coordinates on one such line realizes
the exact order. The candidate need not actually occur in the input.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.Moments
open Ratio Low

variable {I : Type} (S : Finset I) (p : I → Row) (q : Row) (m n l : ℕ) (F : Form I)

def count := (S.filter (fun i => p i=q)).card

lemma separate :
    Disjoint (S.filter fun i => p i=q) (S.filter fun i => p i≠q) := by
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2

lemma copy_U {t : ℚ} {Z : ℕ → Poly} (hu : Uline q (-t) Z = X) :
    ∀ i ∈ S.filter (fun i => p i=q), Uline (p i) (-t) Z = X := by
  intro i hi
  rwa [(Finset.mem_filter.mp hi).2]

lemma copy_V {t : ℚ} {Z : ℕ → Poly} (hv : Vline q (-t) Z = 0) :
    ∀ i ∈ S.filter (fun i => p i=q), correction m n l t Z F p i = 0 := by
  intro i hi
  rw [correction,(Finset.mem_filter.mp hi).2,hv,mul_zero]

theorem lower_bound {t : ℚ} {Z : ℕ → Poly}
    (hu : Uline q (-t) Z=X) (hv : Vline q (-t) Z=0) :
    X^(count S p q) ∣ part m n l t Z F p S := by
  have eq := D7.Order.extract _ _ (fun i => Uline (p i) (-t) Z)
    (correction m n l t Z F p) (free n l t Z F) (separate S p q)
    (copy_U S p q hu) (copy_V S p q m n l F hv)
  rw [Finset.filter_union_filter_not_eq] at eq
  rw [part,eq]
  exact dvd_mul_right _ _

theorem read_multiplicity (hq : positive q) (hP : 3≤q.card)
    (hp : ∀ i ∈ S, positive (p i)) (hl : ∀ i ∈ S, 2≤(p i).card ∧ (p i).card ≤ q.card)
    (hm : 0<m) (hn : 0<n) :
    ∃ (t : ℚ) (Z : ℕ → Poly), 0<t ∧ eval (-t) (poly q)≠0 ∧ Z 0=1 ∧ Z 1=0 ∧
      (∀ i, 2 ≤ i → 0<eval 0 (Z i)) ∧
      (∀ i, i≠q.card → i≠q.card+1 → (Z i).natDegree=0) ∧
      Vline q (-t) Z=0 ∧ Uline q (-t) Z=X ∧
      X^(count S p q) ∣ part m n l t Z F p S ∧
      ¬ X^(count S p q+1) ∣ part m n l t Z F p S := by
  let T := S.filter (fun i => p i ≠ q)
  have fam : Family T p q := {
    valid := hq
    size := hP
    rows := fun i hi => hp i (Finset.mem_filter.mp hi).1
    lengths := fun i hi => hl i (Finset.mem_filter.mp hi).1
    different := fun _ hi => (Finset.mem_filter.mp hi).2 }
  obtain ⟨t,M,ht,hb,hu,hv,hpos,hg,hx⟩ := simultaneous fam l hm hn
  obtain ⟨u,v⟩ := transverse q (-t) M hP hb hu hv
  let Z := line q (-t) M
  refine ⟨t,Z,ht,hb,by simp [Z,line],by simp [Z,line],?_,?_,v,u,?_⟩
  · intro i hi
    rw [show Z=line q (-t) M from rfl,at_origin q (-t) M hi]
    exact hpos i
  · intro i a b
    unfold Z line
    split
    · simp
    split
    · simp
    simp [slope,a,b]
  have reg : ∀ i ∈ T, eval 0 (Uline (p i) (-t) Z) ≠ 0 := by
    intro i hi
    rw [show Z=line q (-t) M from rfl,origin_U]
    exact (hg i hi).1
  have h := D7.Order.exact_order _ _ (fun i => Uline (p i) (-t) Z)
    (correction m n l t Z F p) (free n l t Z F) (separate S p q)
    (copy_U S p q u) (copy_V S p q m n l F v) reg
    (bracket_ne m n l t F p ht hpos (fun i hi => (hg i hi).2) hx)
  rw [Finset.filter_union_filter_not_eq] at h
  exact h

end D7.Moments
