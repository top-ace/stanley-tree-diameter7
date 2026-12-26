import D7.ZeroSquareCalc

/-!
# What the quadratic row data determine

Within a fixed size the available functions are one, L(Z), L(Z²)
and L(Z)². The first two linear sums are obtained from the terminal
multiset at that size. Only the last sum is an additional input.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (z : K)

def squareTotal (A : Multiset Row) (p : ℕ) :=
  ((RowRec.group A p).map fun c => labelSum z c ^ 2).sum

structure RowStats (A B : Multiset Row) : Prop where
  positive : ∀ c ∈ A, 0 < c.card
  sizes : RowRec.profile A = RowRec.profile B
  rows : ∀ p, (RowRec.group A p).sum = (RowRec.group B p).sum
  squares : ∀ p, squareTotal z A p = squareTotal z B p

def QuadraticRow (f : Row → K) : Prop :=
  ∀ p, ∃ a b c d : K, ∀ m : Row, m.card = p →
    f m = a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2

lemma grouped_values (A : Multiset Row) (S : Finset ℕ) (f : Row → K)
    (hs : ∀ i ∈ A, i.card ∈ S) :
    (A.map f).sum = ∑ p ∈ S, ((RowRec.group A p).map f).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.group]
  | cons i A ih =>
    have e (p : ℕ) : ((RowRec.group (i ::ₘ A) p).map f).sum =
        (if p=i.card then f i else 0) + ((RowRec.group A p).map f).sum := by
      by_cases h : p=i.card <;> simp [RowRec.group,h]
    have hi := hs i (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons,Multiset.sum_cons,ih (fun j hj => hs j (Multiset.mem_cons_of_mem hj))]
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',hi,ite_true]

lemma label_total (A : Multiset Row) : (A.map (labelSum z)).sum = labelSum z A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [labelSum]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add]

lemma row_series_total (A : Multiset Row) (p : ℕ) (a b c d : K) :
    ((RowRec.group A p).map fun m =>
      a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2).sum =
    (RowRec.profile A).count p • a + b * labelSum z (RowRec.group A p).sum +
      c * labelSum (z^2) (RowRec.group A p).sum + d * squareTotal z A p := by
  simp only [Multiset.sum_map_add,Multiset.sum_map_mul_left,Multiset.map_const',
    Multiset.sum_replicate,RowRec.group_card,label_total,squareTotal]

variable {z} {A B : Multiset Row}

lemma stats_group (h : RowStats z A B) {f : Row → K} (hf : QuadraticRow z f) (p : ℕ) :
    ((RowRec.group A p).map f).sum = ((RowRec.group B p).map f).sum := by
  obtain ⟨a,b,c,d,hf⟩ := hf p
  have k (U : Multiset Row) : (RowRec.group U p).map f =
      (RowRec.group U p).map fun m =>
        a + b * labelSum z m + c * labelSum (z^2) m + d * labelSum z m ^ 2 := by
    apply Multiset.map_congr rfl
    intro m hm
    exact hf m (Multiset.mem_filter.mp hm).2.symm
  rw [k,k,row_series_total,row_series_total,h.sizes,h.rows,h.squares]

lemma stats_sum (h : RowStats z A B) {f : Row → K} (hf : QuadraticRow z f) :
    (A.map f).sum = (B.map f).sum := by
  let S := (RowRec.profile A).toFinset
  have ha : ∀ i ∈ A, i.card ∈ S := fun i hi =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  have hb : ∀ i ∈ B, i.card ∈ S := by
    unfold S
    rw [h.sizes]
    exact fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)
  rw [grouped_values A S f ha,grouped_values B S f hb]
  exact Finset.sum_congr rfl fun p _ => stats_group h hf p

lemma stats_pos (h : RowStats z A B) : ∀ c ∈ B, 0 < c.card := by
  intro c hc
  have he : c.card ∈ RowRec.profile B := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  rw [←h.sizes] at he
  obtain ⟨d,hd,e⟩ := Multiset.mem_map.mp he
  exact e ▸ h.positive d hd

lemma stats_prod [CharZero K] (h : RowStats z A B)
    {f : Row → Polynomial K} {b : ℕ → K} {l q : Row → K}
    (hl : QuadraticRow z l) (hq : QuadraticRow z q)
    (he : ∀ i : Row, 0 < i.card → TwoTerms (f i) (b i.card) (l i) (q i)) :
    SameTwo (A.map f).prod (B.map f).prod := by
  have hb : A.map (fun c => b c.card) = B.map fun c => b c.card := by
    simpa only [RowRec.profile,Multiset.map_map,Function.comp_def] using congrArg (Multiset.map b) h.sizes
  have u := two_terms_prod A (b:=fun c => b c.card) (fun i hi => he i (h.positive i hi))
  have v := two_terms_prod B (b:=fun c => b c.card) (fun i hi => he i (stats_pos h i hi))
  rw [hb,stats_sum h hl,stats_sum h hq] at u
  exact u.compare v

end D7.Zero
