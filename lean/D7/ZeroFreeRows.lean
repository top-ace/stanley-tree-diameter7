import D7.ZeroFreeProbe

/-!
# Reading the positive rows from the moment products

Truncation forgets only the two lowest coefficients. A row of length
at least two still has the same degree and leading coefficient. At
s=0 this recovers its signed label product. At an indeterminate s
the leading coefficient itself is the product of the linear factors
s−ℓ, and determines the entire row.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [CommRing K] [IsDomain K] (s : K)

def topLabels (c : Row) := (c.map fun j : ℕ => s-(j:K)).prod

lemma row_leading (c : Row) (hc : ∀ i ∈ c, s-(i:K) ≠ 0) :
    (rowForm s c).natDegree = c.card ∧ (rowForm s c).leadingCoeff = topLabels s c := by
  induction c using Multiset.induction_on with
  | empty => simp [rowForm,topLabels]
  | cons i c ih =>
    have hn := hc i (Multiset.mem_cons_self _ _)
    have h : (1:Polynomial K).natDegree < (C (s-i)*X).natDegree := by
      rw [natDegree_C_mul hn,natDegree_one,natDegree_X];decide
    have nz : rowForm s c ≠ 0 := by
      intro hz
      obtain ⟨_,k⟩ := ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))
      rw [hz,leadingCoeff_zero] at k
      apply (show topLabels s c ≠ 0 from ?_) k.symm
      apply Multiset.prod_ne_zero
      intro u
      obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp u
      exact hc j (Multiset.mem_cons_of_mem hj) he
    have e : (linearTip s i).natDegree = 1 := by
      rw [linearTip,natDegree_add_eq_right_of_natDegree_lt h, natDegree_C_mul hn,natDegree_X]
    have f : linearTip s i ≠ 0 := by
      intro he
      rw [he,natDegree_zero] at e
      contradiction
    obtain ⟨l,r⟩ := ih (fun j hj => hc j (Multiset.mem_cons_of_mem hj))
    rw [rowForm,Multiset.map_cons,Multiset.prod_cons,← rowForm,natDegree_mul f nz,e,l,
      Multiset.card_cons,leadingCoeff_mul,r,linearTip,
      leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
    simp [topLabels,add_comm]

lemma strip_leading {f : Polynomial K} (h : 2 ≤ f.natDegree) :
    (upperTerms f).natDegree = f.natDegree ∧ (upperTerms f).leadingCoeff = f.leadingCoeff := by
  have e : (C (f.coeff 0)).natDegree < f.natDegree := by rw [natDegree_C];omega
  have k : (C (f.coeff 1)*X).natDegree < (f-C (f.coeff 0)).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt e]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X];exact h)
  rw [upperTerms,natDegree_sub_eq_left_of_natDegree_lt k,natDegree_sub_eq_left_of_natDegree_lt e,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree k),leadingCoeff_sub_of_degree_lt (degree_lt_degree e)]
  exact ⟨rfl,rfl⟩

lemma upper_leading (c : Row) (hc : ∀ i ∈ c, s-(i:K) ≠ 0) (big : 2 ≤ c.card) :
    (upperRow s c).natDegree = c.card ∧ (upperRow s c).leadingCoeff = topLabels s c := by
  obtain ⟨a,b⟩ := row_leading s c hc
  obtain ⟨e,f⟩ := strip_leading (f:=rowForm s c) (by rw [a];exact big)
  exact ⟨e.trans a,f.trans b⟩

omit [IsDomain K] in
lemma upper_small {c : Row} (h : c.card < 2) : upperRow s c = 0 := by
  have h' : c.card=0 ∨ c.card=1 := by omega
  rcases h' with h'|h'
  · rw [Multiset.card_eq_zero.mp h']
    simp [upperRow,upperTerms,rowForm,coeff_one]
  obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h'
  rw [upperRow,upperTerms]
  simp only [rowForm,Multiset.map_singleton,Multiset.prod_singleton,linearTip,
    coeff_add,coeff_mul_X,coeff_mul_X_zero,coeff_C_zero]
  simp [coeff_one]

lemma filtered_upper {A B : Multiset Row}
    (ha : ∀ c ∈ A, ∀ i ∈ c, s-(i:K) ≠ 0) (hb : ∀ c ∈ B, ∀ i ∈ c, s-(i:K) ≠ 0)
    (e : A.map (upperRow s) = B.map (upperRow s)) :
    (A.filter fun c => 2≤c.card).map (upperRow s) = (B.filter fun c => 2≤c.card).map (upperRow s) := by
  have k (M : Multiset Row) (h : ∀ c ∈ M, ∀ i ∈ c, s-(i:K) ≠ 0) :
      (M.map (upperRow s)).filter (fun f => 2 ≤ f.natDegree) =
      (M.filter fun c => 2≤c.card).map (upperRow s) := by
    rw [Multiset.filter_map]
    apply congrArg (Multiset.map (upperRow s))
    apply Multiset.filter_congr
    intro c hc
    change (2 ≤ (upperRow s c).natDegree) ↔ 2 ≤ c.card
    by_cases l : 2 ≤ c.card
    · rw [(upper_leading s c (h c hc) l).1]
    rw [upper_small s (lt_of_not_ge l),natDegree_zero]
    omega
  rw [← k A ha,← k B hb,e]

def topDatum (s : K) (c : Row) := (c.card,topLabels s c)

lemma upper_data {A B : Multiset Row}
    (ha : ∀ c ∈ A, ∀ i ∈ c, s-(i:K) ≠ 0) (hb : ∀ c ∈ B, ∀ i ∈ c, s-(i:K) ≠ 0)
    (e : A.map (upperRow s) = B.map (upperRow s)) :
    (A.filter fun c => 2≤c.card).map (topDatum s) = (B.filter fun c => 2≤c.card).map (topDatum s) := by
  let f := fun q : Polynomial K => (q.natDegree,q.leadingCoeff)
  have k (M : Multiset Row) (h : ∀ c ∈ M, ∀ i ∈ c, s-(i:K) ≠ 0) :
      ((M.filter fun c => 2≤c.card).map (upperRow s)).map f =
      (M.filter fun c => 2≤c.card).map (topDatum s) := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c hc
    obtain ⟨hm,hp⟩ := Multiset.mem_filter.mp hc
    obtain ⟨l,r⟩ := upper_leading s c (h c hm) hp
    exact Prod.ext l r
  rw [← k A ha,← k B hb,filtered_upper s ha hb e]

end D7.Zero
