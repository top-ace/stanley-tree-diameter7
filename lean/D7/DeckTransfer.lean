import D7.SeriesDifference

/-! # Reading the first difference from a sum of regular families -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

lemma select_card (s : Row) (k : ℕ) :
    s.powerset.filter (fun L => L.card=k)=s.powersetCard k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [Multiset.powersetCard_zero_right]
  | cons i s ih =>
    rw [Multiset.powerset_cons,Multiset.filter_add,Multiset.filter_map]
    cases k with
    | zero => rw [ih];simp
    | succ k => simp [ih,Multiset.powersetCard_cons]

variable {R : Type} [CommRing R]

lemma select_sum (W : Multiset Row) (f : Row → R) (k : ℕ) :
    ((W.filter fun L => L.card=k).map f).sum =
    (W.map fun L => if L.card=k then f L else 0).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons L W ih =>
    by_cases e : L.card=k <;> simp [e,ih]

lemma power_expand (s : Row) (f : Row → R) (j : ℕ)
    (small : ∀ L : Row, j<L.card → f L=0) :
    (s.powerset.map f).sum =
      ∑ k ∈ Finset.range (j+1), ((s.powersetCard k).map f).sum := by
  simp_rw [←select_card,select_sum,←Multiset.sum_map_sum]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro L _
  by_cases h : L.card≤j
  · simp [Finset.mem_range,Nat.lt_succ_of_le h]
  simp [small _ (not_le.mp h)]

lemma expansion {f : Row → R⟦X⟧} (reg : Regular f) (s : Row) (j : ℕ) :
    coeff j (f s)=∑ k ∈ Finset.range (j+1),
      ((s.powersetCard k).map fun L => coeff j (diff L f 0)).sum := by
  have e := congrArg (coeff j) (newton f s 0)
  rw [add_zero,map_multiset_sum,Multiset.map_map] at e
  exact e.symm.trans (power_expand s _ j fun L h => X_pow_dvd_iff.mp (reg L 0) j h)

def total (A : Bag) (f : ℕ → Row → R) : R := (A.map fun a => f a.1 a.2).sum

lemma total_cons (f : ℕ → Row → R) (a : Tag) (A : Bag) :
    total (a ::ₘ A) f=f a.1 a.2+total A f := by simp [total]

lemma total_add (f : ℕ → Row → R) (A B : Bag) :
    total (A+B) f=total A f+total B f := by simp [total]

variable {F : ℕ → Row → R⟦X⟧} {A B : Bag} {j : ℕ}

lemma total_expansion (reg : ∀ h, Regular (F h)) (A : Bag) (j : ℕ) :
    coeff j (total A F)=∑ k ∈ Finset.range (j+1),
      total (slice k A) (fun h L => coeff j (diff L (F h) 0)) := by
  induction A using Multiset.induction_on with
  | empty => simp [total,slice]
  | cons a A ih =>
    simp only [total_cons,map_add,ih,expansion (reg a.1),one,total_add,Finset.sum_add_distrib]
    simp [total,pick,Multiset.map_map]

lemma total_top (F : ℕ → Row → R⟦X⟧) (A : Bag) (j : ℕ) :
    total (slice j A) (fun h L => coeff j (diff L (F h) 0))=
      total (slice j A) (fun h => top (F h)) := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨b,_,_,_,h⟩ := picked ha
  simp only [top,h]

theorem transfer (reg : ∀ h, Regular (F h)) (e : Below j A B) :
    X^j ∣ total A F-total B F ∧
    coeff j (total A F-total B F)=total (slice j A) (fun h => top (F h))-
      total (slice j B) (fun h => top (F h)) := by
  constructor
  · rw [X_pow_dvd_iff]
    intro n hn
    rw [map_sub,sub_eq_zero,total_expansion reg,total_expansion reg]
    exact Finset.sum_congr rfl fun i hi => by rw [e i (lt_of_le_of_lt
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn)]
  rw [map_sub,total_expansion reg,total_expansion reg,Finset.sum_range_succ,
    Finset.sum_range_succ,total_top,total_top]
  rw [add_sub_add_comm,add_eq_right,sub_eq_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [e i (Finset.mem_range.mp hi)]

end D7.FD
