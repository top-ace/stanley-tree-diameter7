import D7.RowRecLaurent

/-!
# Recovering the last missing moment

Once all entries supported on labels at least two agree, positive
labels and constant row width restore the remaining entries by
translation. The lower moments remove the lower binomial terms.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {S : Finset ℕ} {n p : ℕ} {A B W U : Side}

lemma valid.add (a : valid A) (b : valid B) : valid (A+B) :=
  fun c hc => (Multiset.mem_add.mp hc).elim (a c) (b c)

lemma Below.add {V : Side} (a : Below A B n) (b : Below U V n) : Below (A+U) (B+V) n := by
  intro z k hk lt
  rw [rowMoment_add,rowMoment_add,a z k hk lt,b z k hk lt]

lemma TopAgreement.low (h : TopAgreement W U S n) (hw : Covers W S) (hu : Covers U S)
    (z : Vector) (low : ∀ i, i<2 → z i=0) : rowMoment W z (n+2)=rowMoment U z (n+2) := by
  have e : mask W 0 z (n+2)=mask U 0 z (n+2) := by
    rw [mask_words hw z low,mask_words hu z low]
    apply Finset.sum_congr rfl
    intro t _
    rw [zero_add,h (tailBag t) (by simp [tailBag])]
    intro i hi
    simp only [tailBag,Multiset.mem_coe,List.mem_ofFn] at hi
    obtain ⟨j,rfl⟩ := hi
    exact (t j).property
  simpa [mask,mass,atom,rowMoment,moment,Multiset.map_map] using e

def atOne (z : Vector) : Vector := fun i => if i=0 then 0 else z i-z 1

lemma atOne_low (z : Vector) (i : ℕ) (hi : i<2) : atOne z i=0 := by
  interval_cases i <;> simp [atOne]

lemma rowMoment_translate (sw : rowsOf p W) (vw : valid W) (z : Vector) (m : ℕ) :
    rowMoment W (atOne z) m=rowMoment W z m+
      ∑ k∈Finset.range m, ((-(p*z 1))^(m-k)*(m.choose k : ℚ))*rowMoment W z k := by
  have er (h : ℕ → ℚ) (j : ℕ) : rowMoment W h j=mass W (fun c => form h c^j) := by
    simp [rowMoment,moment,mass,Multiset.map_map]
  simp only [er,←mass_scale]
  rw [←mass_sum,←mass_add]
  apply mass_congr
  intro c hc
  have ec : form (atOne z) c=form (fun i => z i-z 1) c := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro i hi
    exact ite_eq_right (vw c hc i hi).ne'
  rw [ec,form_shift,sw c hc,sub_eq_add_neg,add_pow,Finset.sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem TopAgreement.extend (h : TopAgreement W U S n) (hw : Covers W S)
    (hu : Covers U S) (sw : rowsOf p W) (su : rowsOf p U) (vw : valid W) (vu : valid U)
    (same : W.card=U.card) (below : Below W U (n+2)) : Below W U (n+3) := by
  intro z j hj lt
  by_cases hs : j<n+2
  · exact below z j hj hs
  have he := h.low hw hu (atOne z) (atOne_low z)
  rw [rowMoment_translate sw vw,rowMoment_translate su vu] at he
  rw [show j=n+2 by omega]
  apply add_right_cancel (b:=∑ k∈Finset.range (n+2),
    ((-(p*z 1))^(n+2-k)*((n+2).choose k : ℚ))*rowMoment W z k)
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rcases eq_zero_or_pos k with rfl|pos
  · simp [rowMoment,moment,Multiset.map_const',same]
  · rw [below z k pos (Finset.mem_range.mp hk)]

theorem TopAgreement.recover (h : TopAgreement W U S n) (hw : Covers W S)
    (hu : Covers U S) (sw : rowsOf p W) (su : rowsOf p U) (vw : valid W) (vu : valid U)
    (cw : W.card=n+2) (cu : U.card=n+2) (eq : G labels W=G labels U) : W=U := by
  have same := cw.trans cu.symm
  have below := G_lower same eq
  rw [cw] at below
  have high := h.extend hw hu sw su vw vu same below
  apply separate_rows
  intro r
  apply moments_determine (by rw [Multiset.card_map,Multiset.card_map,same])
  intro j hj le
  rw [Multiset.card_map,cw] at le
  exact high _ j hj (by omega)

end D7.RowRec
