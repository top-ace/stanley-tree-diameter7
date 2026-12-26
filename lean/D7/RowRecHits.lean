import D7.RowRecPolar

/-!
# A label used in few rows

The first unavailable elementary coefficient detects how many rows
contain the label. Positivity is used only for the nonzero integer
entries of that coordinate.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def hits (W : Side) (a : ℕ) := W.filter fun c => a∈c

def multiplicities (W : Side) (a : ℕ) := (hits W a).map (fun c => c.count a)

def level (W : Side) (a v : ℕ) := W.filter fun c => v=c.count a

lemma hits_mem {W : Side} {a : ℕ} {c : Row} : c∈hits W a ↔ c∈W ∧ a∈c :=
  Multiset.mem_filter

lemma mult_pos {W : Side} {a v : ℕ} (hv : v∈multiplicities W a) : 0<v := by
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hv
  exact Multiset.count_pos.mpr (hits_mem.mp hc).2

lemma mult_card (W : Side) (a : ℕ) : (multiplicities W a).card=(hits W a).card :=
  Multiset.card_map _ _

lemma mult_level (W : Side) (a v : ℕ) (hv : 0<v) :
    (multiplicities W a).count v=(level W a v).card := by
  rw [multiplicities,Multiset.count_map,hits,Multiset.filter_filter,level]
  congr 1
  apply Multiset.ext'
  intro c
  rw [Multiset.count_filter,Multiset.count_filter]
  by_cases he : v=c.count a
  · have hc : a∈c := Multiset.count_pos.mp (he ▸ hv)
    simp [he,hc]
  · simp [he]

lemma positive_elementary (L : Multiset ℚ) (pos : ∀ x∈L, 0<x) (i : ℕ) :
    0≤(elementary L).coeff i ∧ (i≤L.card → 0<(elementary L).coeff i) := by
  induction L using Multiset.induction_on generalizing i with
  | empty =>
    cases i <;> simp [elementary,coeff_one]
  | cons a L ih =>
    have ha := pos a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hpos : ∀ x∈L, 0<x := fun x hx => pos x (Multiset.mem_cons.mpr (Or.inr hx))
    cases i with
    | zero => simp [elementary_zero]
    | succ i =>
      rw [elementary_cons,add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul,
        Multiset.card_cons]
      have h₁ := ih hpos (i+1)
      have h₂ := ih hpos i
      exact ⟨add_nonneg h₁.1 (mul_nonneg ha.le h₂.1),fun h =>
        add_pos_of_nonneg_of_pos h₁.1 (mul_pos ha (h₂.2 (by omega)))⟩

lemma positive_moment_bound {L M : Multiset ℚ} {h : ℕ}
    (pos : ∀ x∈M, 0<x) (len : L.card+1<h)
    (same : ∀ j, 0<j → j<h → moment L j=moment M j) : M.card≤L.card := by
  by_contra! lt
  have hz := newton_low same (L.card+1) len
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (elementary_bound L))] at hz
  exact (positive_elementary M pos _).2 lt |>.ne hz

lemma positive_moments {L M : Multiset ℚ} {h : ℕ}
    (posL : ∀ x∈L, 0<x) (posM : ∀ x∈M, 0<x) (len : L.card+1<h)
    (same : ∀ j, 0<j → j<h → moment L j=moment M j) : L=M := by
  have hle := positive_moment_bound posM len same
  have hge := positive_moment_bound (M:=L) (L:=M) (h:=h) posL (by omega)
    (fun j hj lt => (same j hj lt).symm)
  exact moments_determine (le_antisymm hge hle) (fun j hj lt => same j hj (by omega))

lemma coordinate_moments (W : Side) (a j : ℕ) (hj : 0<j) :
    moment ((multiplicities W a).map (Nat.cast : ℕ → ℚ)) j=rowMoment W (coordinate a) j := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,hits,multiplicities]
  | cons c W ih =>
    rw [rowMoment_cons,form_coordinate,←ih]
    unfold multiplicities hits
    by_cases h : a∈c
    · rw [Multiset.filter_cons_of_pos (p:=fun c : Row => a∈c) (a:=c) _ h,Multiset.map_cons,Multiset.map_cons,moment_cons]
    · rw [Multiset.filter_cons_of_neg (p:=fun c : Row => a∈c) (a:=c) _ h,Multiset.count_eq_zero.mpr h,Nat.cast_zero,
        zero_pow hj.ne',zero_add]

theorem Below.sparse {W U : Side} {h a : ℕ} (low : Below W U h)
    (len : (hits W a).card + 1<h) : multiplicities W a=multiplicities U a := by
  apply Multiset.map_injective (f:=Nat.cast (R:=ℚ)) Nat.cast_injective
  have pos (V : Side) : ∀ x∈(multiplicities V a).map (Nat.cast : ℕ → ℚ), 0<x := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.cast_pos.mpr (mult_pos hv)
  apply positive_moments (h:=h) (pos W) (pos U) (by rwa [Multiset.card_map,mult_card])
  intro j hj lt
  rw [coordinate_moments _ _ _ hj,coordinate_moments _ _ _ hj,low _ _ hj lt]

end D7.RowRec
