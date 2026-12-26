import D7.RowRecDivisor

/-!
# Expanding a contraction as a sum over ordered selections

We index the two marked choices separately, followed by n more choices
with repetition. The input coefficient depends only on the multiset of
all n+2 labels.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def large (S : Finset ℕ) := S.filter fun i => 2 ≤ i

abbrev Selection (S : Finset ℕ) (n : ℕ) := S × S × (Fin n → S)

def tailBag {S : Finset ℕ} {n : ℕ} (t : Fin n → S) : Row :=
  ↑(List.ofFn fun i => (t i).val)

def word {S : Finset ℕ} {n : ℕ} (a : Selection S n) :=
  a.1.val ::ₘ a.2.1.val ::ₘ tailBag a.2.2

lemma word_card {S : Finset ℕ} {n : ℕ} (a : Selection S n) :
    (word a).card=n+2 := by simp [word,tailBag]

lemma word_mem {S : Finset ℕ} {n : ℕ} (a : Selection S n) :
    ∀ i∈word a, i∈S := by
  intro i hi
  simp only [word,tailBag,Multiset.mem_cons,Multiset.mem_coe,List.mem_ofFn] at hi
  rcases hi with rfl|rfl|⟨j,rfl⟩
  · exact a.1.property
  · exact a.2.1.property
  · exact (a.2.2 j).property

variable {R : Type} [CommRing R] [Algebra ℚ R] {S : Finset ℕ} {n : ℕ}

lemma atom_tail (c I : Row) (t : Fin n → S) :
    atom c (I+tailBag t)=atom c I*∏ i, col c (t i).val := by
  rw [atom,Multiset.map_add,Multiset.prod_add,tailBag,Multiset.map_coe,List.map_ofFn,
    Multiset.prod_coe,List.prod_ofFn]; rfl

omit [Algebra ℚ R] in
lemma form_large (z : ℕ → R) (low : ∀ i, i<2 → z i=0) (c : Row) (hs : ∀ i∈c, i∈S) :
    form z c=∑ i : large S, (c.count i.val:R)*z i.val := by
  rw [form_sum_finite c S hs,Finset.univ_eq_attach,Finset.sum_attach (large S) (fun i => (c.count i:R)*z i)]
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hn
  exact le_of_not_gt (fun lt => hn (by rw [low i lt,mul_zero]))

lemma mask_words {W : Side} (hw : Covers W S) (z : ℕ → R) (low : ∀ i, i<2 → z i=0)
    (I : Row) (n : ℕ) :
    mask W I z n = ∑ t : Fin n → large S, (∏ i, z (t i).val) *
       algebraMap ℚ R (table W (I+tailBag t)) := by
  unfold mask table
  simp only [map_multiset_sum,Multiset.map_map,Function.comp_def]
  change _=∑ t : Fin n → large S, (∏ i, z (t i).val) *
    mass W (fun c => algebraMap ℚ R (atom c (I+tailBag t)))
  simp only [←mass_scale]
  rw [←mass_sum]
  apply mass_congr
  intro c hc
  rw [form_large z low c (hw _ hc)]
  have hp : (∑ i : large S, (c.count i.val:R)*z i.val)^n =
      ∑ t : Fin n → large S, ∏ i, (c.count (t i).val:R)*z (t i).val := by
    rw [←Fintype.prod_sum (κ:=fun _ : Fin n => ↥(large S))
      (fun _ i => (c.count i.val:R)*z i.val)]
    simp
  rw [hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [atom_tail,map_mul,map_prod,Finset.prod_mul_distrib]
  simp only [col,map_natCast]
  ring

def sample (D : ℕ → ℕ → R) (z : ℕ → R) (a : Selection S n) :=
  D a.1.val a.2.1.val*(∏ i, z (a.2.2 i).val)

lemma contraction_words (D : ℕ → ℕ → R) (z : ℕ → R) (low : ∀ i, i<2 → z i=0)
    (left : ∀ i j, i<2 → D i j=0) (right : ∀ i j, j<2 → D i j=0)
    {W : Side} (hw : Covers W S) (n : ℕ) :
    contraction D W S z n = ∑ a : Selection (large S) n,
      sample D z a * algebraMap ℚ R (table W (word a)) := by
  let f := fun i j => D i j * mask W (i ::ₘ j ::ₘ 0) z n
  have eq : contraction D W S z n=∑ i∈large S, ∑ j∈large S, f i j := by
    rw [contraction]
    symm
    apply Eq.trans (b:=∑ i∈large S, ∑ j∈S, f i j)
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_filter_of_ne
      exact fun j _ hn => le_of_not_gt (fun lt => hn (by unfold f; rw [right i j lt,zero_mul]))
    · apply Finset.sum_filter_of_ne
      intro i _ hn
      apply le_of_not_gt
      intro lt
      apply hn
      exact Finset.sum_eq_zero (fun j _ => by unfold f; rw [left i j lt,zero_mul])
  rw [eq,←Finset.sum_attach (large S) (fun i => ∑ j∈large S, f i j),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_attach (large S) (f i.val),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [mask_words hw z low,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [sample,word,Multiset.cons_add,zero_add,mul_assoc]

end D7.RowRec
