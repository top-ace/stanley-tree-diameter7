import D7.Cutoff

/-!
# Labelled positions for a multiset

We use order statistics to index repeated positions separately. At
level N all labels at least N can be replaced by N, and the rule
extends to monomials of lower total degree by padding with N.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Cutoff
open Initial SeriesOps

def below (n : Mon) (t : ℕ) := n.sum (fun i u => if ofDual i < t then u else 0)

lemma below_mono (n : Mon) : Monotone (below n) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ofDual i < a
  · simp [h,h.trans_le hab]
  · simp [h]

lemma below_le (n : Mon) (t : ℕ) : below n t ≤ weight n := by
  rw [weight,Finsupp.weight_apply]
  apply Finset.sum_le_sum
  intro i _
  simp
  split <;> simp

lemma below_next (n : Mon) (t : ℕ) :
    below n (t+1) = below n t + n (toDual t) := by
  have e (i : ℕᵒᵈ) :
      (if ofDual i<t+1 then n i else 0) =
      (if ofDual i<t then n i else 0) + (if i=toDual t then n i else 0) := by
    by_cases h : i=toDual t
    · simp [h]
    have hn : ofDual i ≠ t := h
    rw [ite_eq_right h,add_zero]
    have ht : ofDual i<t+1 ↔ ofDual i<t := by omega
    simp only [ht]
  unfold below Finsupp.sum
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [Finsupp.notMem_support_iff.mp h]

lemma below_high (n : Mon) {t : ℕ} {i : ℕᵒᵈ} (hi : t≤ofDual i) :
    below (n+Finsupp.single i 1) t = below n t := by
  unfold below
  rw [Finsupp.sum_add_index' (by intro; simp) (by intros; split <;> simp),
    Finsupp.sum_single_index (by simp),ite_eq_right (not_lt.mpr hi),add_zero]

def Has (n : Mon) (i : ℕ) := ∃ k, i < below n (k+1)

lemma has_of_lt {n : Mon} {i : ℕ} (h : i<weight n) : Has n i := by
  let u := n.support.sup ofDual
  have e : below n (u+1) = weight n := by
    rw [weight,Finsupp.weight_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hlt : ofDual k < u+1 := Nat.lt_succ_of_le (Finset.le_sup hk)
    simp [hlt]
  exact ⟨u,by rwa [e]⟩

def value (n : Mon) (i : ℕ) := if h : Has n i then Nat.find h else 0
def cap (n : Mon) (i N : ℕ) := if Has n i then min N (value n i) else N

lemma value_lt {n : Mon} {i : ℕ} (h : Has n i) (q : ℕ) :
    value n i < q ↔ i < below n q := by
  rw [value,dite_eq_left h]
  constructor
  · exact fun lt => (Nat.find_spec h).trans_le (below_mono n lt)
  intro hq
  cases q with
  | zero => simp [below] at hq
  | succ q => exact Nat.lt_succ_of_le (Nat.find_min' h hq)

lemma cap_lt (n : Mon) (i : ℕ) {q N : ℕ} (h : q≤N) :
    cap n i N < q ↔ i < below n q := by
  by_cases hv : Has n i
  · rw [cap,ite_eq_left hv,min_lt_iff,or_iff_right (not_lt.mpr h),value_lt hv]
  rw [cap,ite_eq_right hv,iff_of_false (not_lt.mpr h)]
  intro hi
  exact hv ⟨q,hi.trans_le (below_mono n (Nat.le_succ _))⟩

lemma cap_le (n : Mon) (i N : ℕ) : cap n i N ≤ N := by
  unfold cap
  split
  · apply min_le_left
  · exact le_rfl

lemma cap_high {v : ℕᵒᵈ} {N : ℕ} (h : N≤ofDual v) (n : Mon) (i : ℕ) :
    cap (n+Finsupp.single v 1) i N = cap n i N := by
  have same (q) (hq : q ≤ N) :
      cap (n+Finsupp.single v 1) i N < q ↔ cap n i N < q := by
    rw [cap_lt _ _ hq,below_high n (hq.trans h),cap_lt _ _ hq]
  exact le_antisymm
    (le_of_not_gt fun he => lt_irrefl _ ((same _ (cap_le _ _ _)).mpr he))
    (le_of_not_gt fun he => lt_irrefl _ ((same _ (cap_le _ _ _)).mp he))

lemma cap_down (n : Mon) (i N : ℕ) : min N (cap n i (N+1)) = cap n i N := by
  unfold cap
  split <;> omega

lemma count_lt {n : Mon} {j : ℕ} (h : weight n=j) (q : ℕ) :
    (Finset.univ.filter (fun i : Fin j => value n i.val < q)).card = below n q := by
  have test (i : Fin j) : value n i.val < q ↔ i.val < below n q :=
    value_lt (has_of_lt (h.symm ▸ i.isLt)) _
  have le : below n q ≤ j := (below_le n q).trans h.le
  by_cases eq : below n q=j
  · simp [test,eq]
  let k : Fin j := ⟨below n q,by omega⟩
  have e : Finset.univ.filter (fun i : Fin j => value n i.val < q) = Finset.Iio k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,test]
    rfl
  rw [e,Fin.card_Iio]

theorem multiplicity {n : Mon} {j : ℕ} (h : weight n=j) (q : ℕ) :
    (Finset.univ.filter (fun i : Fin j => value n i.val = q)).card = n (toDual q) := by
  have e : Finset.univ.filter (fun i : Fin j => value n i.val < q+1) =
      Finset.univ.filter (fun i : Fin j => value n i.val < q) ∪
      Finset.univ.filter (fun i : Fin j => value n i.val = q) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.univ.filter (fun i : Fin j => value n i.val < q))
      (Finset.univ.filter (fun i : Fin j => value n i.val = q)) := by
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
  have c := count_lt h (q+1)
  rw [e,Finset.card_union_of_disjoint hd,count_lt h,below_next] at c
  exact Nat.add_left_cancel c

end D7.Cutoff
