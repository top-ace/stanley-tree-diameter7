import D7.ZeroEdgeUnique

/-!
# Separating all labels within each parent type

First use the share independence theorem over the rationals, with
all second coordinates zero, for a multiset of terminal labels.
Then group terminal edges by the entire pair (degree, label), and
apply the theorem over the field of rational functions in z.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def tipIndex (i : ℕ) : Kind := (i,0)

def tipRow (S : TypedTable) (t : Kind) :=
  (S.filter fun a => a.1 = t).map Prod.snd

variable {F : Type} [Field F]

lemma const_sum (a b : F) : constY (a+b) = constY a + constY b := by
  simp [constY]

lemma const_diff (a b : F) : constY (a-b) = constY a - constY b := by
  simp [constY]

lemma terminal_response (i : ℕ) : typeShare (varY ℚ) (constY 1) (tipIndex i) =
    response ((varY ℚ)^i) := by simp [typeShare,edgeWeight,tipIndex]

lemma terminal_group (a : Row) (S : Finset Kind) (ha : ∀ i ∈ a, tipIndex i ∈ S) :
    tipShares (varY ℚ) a =
      ∑ k ∈ S, typeShare (varY ℚ) (constY 1) k *
        constY ((((a.map tipIndex).count k : ℕ) : ℚ)) := by
  induction a using Multiset.induction_on with
  | empty => simp [tipShares,constY]
  | cons i a ih =>
    have he := ha i (Multiset.mem_cons_self ..)
    have hc (k : Kind) :
        constY ((((i ::ₘ a).map tipIndex).count k : ℕ) : ℚ) =
          (if k=tipIndex i then 1 else 0) + constY (((a.map tipIndex).count k : ℕ) : ℚ) := by
      by_cases h : k=tipIndex i <;> simp [h,constY,add_comm]
    rw [tipShares,Multiset.map_cons,Multiset.sum_cons,←tipShares,
      ih (fun j hj => ha j (Multiset.mem_cons_of_mem hj))]
    simp only [hc,mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
      he,ite_true,terminal_response]

lemma tipShares_inj {a b : Row} (ha : ∀ i ∈ a, 0 < i) (hb : ∀ i ∈ b, 0 < i)
    (he : tipShares (varY ℚ) a = tipShares (varY ℚ) b) : a = b := by
  let S := ((a+b).map tipIndex).toFinset
  have mem (k : Kind) : k ∈ S ↔ ∃ i ∈ a+b, tipIndex i=k :=
    Multiset.mem_toFinset.trans Multiset.mem_map
  have h (k : Kind) (hk : k ∈ S) : 0 < k.1 ∧ k.2=0 := by
    obtain ⟨i,hi,rfl⟩ := (mem _).mp hk
    exact ⟨(Multiset.mem_add.mp hi).elim (ha i) (hb i),rfl⟩
  rw [terminal_group a S (fun i hi => (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inl hi),rfl⟩),
    terminal_group b S (fun i hi => (mem _).mpr ⟨i,Multiset.mem_add.mpr (.inr hi),rfl⟩)] at he
  let c := fun k : Kind => (((a.map tipIndex).count k : ℕ) : ℚ) - ((b.map tipIndex).count k : ℕ)
  have e : ∀ k ∈ S, c k = 0 := by
    apply type_shares_independent 1 c one_ne_zero (fun k hk => (h k hk).1)
      (.inr fun k hk => (h k hk).2)
    simp only [c,const_diff,mul_sub,Finset.sum_sub_distrib,he,sub_self]
  apply Multiset.map_injective (show Function.Injective tipIndex from fun _ _ k => congrArg Prod.fst k)
  apply Multiset.ext.mpr
  intro k
  by_cases hk : k ∈ S
  · exact Nat.cast_injective (sub_eq_zero.mp (e k hk))
  have hn : k ∉ a.map tipIndex + b.map tipIndex := by simpa [S] using hk
  rw [Multiset.mem_add,not_or] at hn
  rw [Multiset.count_eq_zero.mpr hn.1,Multiset.count_eq_zero.mpr hn.2]

lemma tip_row_cons (a : Kind × ℕ) (l : TypedTable) (k : Kind) :
    tipRow (a ::ₘ l) k = if k=a.1 then a.2 ::ₘ tipRow l k else tipRow l k := by
  by_cases h : k=a.1
  · simp [h,tipRow]
  simp [h,Ne.symm h,tipRow]

lemma terminal_const (z : F) (i : ℕ) : response (constY z ^ i) = constY (response (z^i)) := by
  let ι := (embedY F).comp C
  change response (ι z ^ i) = ι (response (z^i))
  rw [response,response,map_div₀,map_sub,map_one,map_pow]

lemma typed_group (z : F) (l : TypedTable) (S : Finset Kind) (hl : ∀ a ∈ l, a.1 ∈ S) :
    tableCost (varY F) (constY z) l =
      ∑ k ∈ S, typeShare (varY F) (constY z) k * constY (tipShares z (tipRow l k)) := by
  induction l using Multiset.induction_on with
  | empty => simp [tableCost,constY,tipShares,tipRow]
  | cons a l ih =>
    have he := hl a (Multiset.mem_cons_self ..)
    have hc (k : Kind) : constY (tipShares z (tipRow (a ::ₘ l) k)) =
        (if k=a.1 then response (constY z ^ a.2) else 0) + constY (tipShares z (tipRow l k)) := by
      by_cases h : k=a.1 <;> simp [tip_row_cons,h,tipShares,const_sum,terminal_const]
    rw [tableCost,Multiset.map_cons,Multiset.sum_cons,←tableCost,
      ih (fun j hj => hl j (Multiset.mem_cons_of_mem hj))]
    simp only [hc,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',he,ite_true]

lemma tip_row_positive {l : TypedTable} (h : ValidTable l) (k : Kind) :
    ∀ i ∈ tipRow l k, 0 < i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hi
  exact (h a (Multiset.mem_filter.mp ha).1).2

end D7.Zero
