import D7.Original

/-!
# Position count for the scalar of each ordered block type

The index set of labels is the finite union of the actual and the
requested supports. A request for a missing or overused label is
allowed and has exactly zero choices.
-/

noncomputable section
open scoped Classical
namespace D7.SeriesOps
open Partitions Initial

lemma finite_selection {I B : Type} [Fintype I] [Fintype B]
    (u : I → ℕ) (g : I → B → ℕ) (e : Option B) (k : ℕ) (c : ℚ) :
    c * (Nat.card (Selection u g e k) : ℚ) / (Fintype.card B).factorial =
    c * (∏ i, ((u i).descFactorial (∑ b, g i b) : ℚ)) *
      Nat.stirlingSecond ((∑ i, u i)+1-(∑ i, ∑ b, g i b)-markCount e) k /
      ((Fintype.card B).factorial * (∏ i, ∏ b, ((g i b).factorial : ℚ))) := by
  rw [Nat.card_eq_fintype_card]
  exact selected_coefficient u g e k c

variable {h : ℕ} (n : Mon) (b : Scheme h)

def alphabet := n.support ∪ (vector b).support

lemma degree_on {m : Mon} {s : Finset ℕᵒᵈ} (h : m.support ⊆ s) :
    (∑ i : s, m i) = Finsupp.degree m := by
  rw [Finset.sum_coe_sort,Finsupp.degree_apply]
  exact (Finset.sum_subset h (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm

lemma degree_weight (m : Mon) : Finsupp.degree m = weight m := by
  rw [weight,Finsupp.weight_apply,Finsupp.degree_apply]
  simp [Finsupp.sum]

lemma factorials :
    (∏ i : alphabet n b, ∏ k, ((b.labels k i).factorial : ℚ)) =
    ∏ k, ∏ i ∈ (b.labels k).support, ((b.labels k i).factorial : ℚ) := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  rw [Finset.prod_coe_sort (alphabet n b) (fun i => ((b.labels k i).factorial : ℚ))]
  have h : b.labels k ≤ vector b :=
    Finset.single_le_sum (f:=fun i => b.labels i) (fun _ _ => zero_le) (Finset.mem_univ k)
  have hs := (Finsupp.support_mono h).trans (Finset.subset_union_right (s₁:=n.support))
  exact (Finset.prod_subset hs
    (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi]; simp)).symm

theorem scalar_card {j : ℕ} (hw : weight n = j) :
    falling n (vector b) * scalar j b =
      mu b.q * (Nat.card (Selection (fun i : alphabet n b => n i)
        (fun i k => b.labels k i) b.mark (b.q-b.r)) : ℚ) / b.r.factorial := by
  have eq := finite_selection (fun i : alphabet n b => n i)
    (fun i k => b.labels k i) b.mark (b.q-b.r) (mu b.q)
  have hd : (∑ i : alphabet n b, n i)=j := by
    rw [degree_on (show n.support ⊆ alphabet n b from Finset.subset_union_left),degree_weight,hw]
  have hs : (vector b).support ⊆ alphabet n b := Finset.subset_union_right
  have e (i : alphabet n b) : (∑ k, b.labels k i) = vector b i :=
    (Finsupp.finsetSum_apply _ _ _).symm
  have hp : (∏ i : alphabet n b, ((n i).descFactorial (vector b i) : ℚ)) =
      falling n (vector b) := by
    rw [Finset.prod_coe_sort (alphabet n b)
      (fun i => ((n i).descFactorial (vector b i) : ℚ))]
    exact (full_product n (vector b) _ hs).symm
  simp only [e,Fintype.card_fin,factorials,hd,hp,degree_on hs] at eq
  rw [eq,scalar,←mul_div_assoc,←mul_assoc, mul_comm (falling _ _) (mu _)]

end D7.SeriesOps
