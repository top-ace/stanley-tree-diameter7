import D7.Positions

/-!
# Turning on the numerator variables one index at a time

A partition is a setoid on the ordinary positions plus one mark.
Labels larger than the cutoff cannot influence a retained numerator.
The increment is divisible by the variable of the new level.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Cutoff
open Partitions Initial SeriesOps

abbrev Positions (j : ℕ) := Option (Fin j)
abbrev Split (j : ℕ) := Setoid (Positions j)

variable {j : ℕ}

def mass (s : Split j) (w : Positions j → ℕ) (b : Quotient s) : ℕ :=
  ∑ i, if Quotient.mk s i=b then w i else 0

lemma mass_ge (s : Split j) (w : Positions j → ℕ) {b : Quotient s}
    (i : Positions j) (h : Quotient.mk s i=b) : w i ≤ mass s w b := by
  have t := Finset.single_le_sum
    (f:=fun k => if Quotient.mk s k=b then w k else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ite_eq_left h] at t
  exact t

lemma mass_pos (s : Split j) (w : Positions j → ℕ)
    (pos : ∀ i, 0<w i) (b : Quotient s) : 0 < mass s w b := by
  obtain ⟨i,e⟩ := Quotient.mk_surjective b
  exact (pos i).trans_le (mass_ge s w i e)

def useLevel (N t : ℕ) : PS := if t≤N then Y t else 1

lemma same_numerator (s : Split j) (w v : Positions j → ℕ) (h N : ℕ)
    (hh : 0<h) (hv : ∀ i, min N (w i)=min N (v i)) (b : Quotient s) :
    useLevel N (h+mass s w b) = useLevel N (h+mass s v b) := by
  by_cases ex : ∃ i, Quotient.mk s i=b ∧ N ≤ w i
  · obtain ⟨i,e,le⟩ := ex
    have a := le.trans (mass_ge s w i e)
    have h' := hv i
    have z : N ≤ v i := by omega
    have c := z.trans (mass_ge s v i e)
    rw [useLevel,useLevel,ite_eq_right (by omega),ite_eq_right (by omega)]
  have e : mass s w b = mass s v b := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Quotient.mk s i=b
    · have lt : ¬ N ≤ w i := fun k => ex ⟨i,hi,k⟩
      have same := hv i
      rw [ite_eq_left hi,ite_eq_left hi]
      omega
    · rw [ite_eq_right hi,ite_eq_right hi]
  rw [e]

def kernel (h : ℕ) (w : Positions j → ℕ) (F : ℕ → PS) : PS :=
  ∑ s : Split j, MvPowerSeries.C (mu (number _ s)) * (1+y h)^(number _ s) *
      ∏ b : Quotient s, F (h+mass s w b)

lemma same_level (w v : Positions j → ℕ) (h N : ℕ)
    (hh : 0<h) (hv : ∀ i, min N (w i)=min N (v i)) :
    kernel h w (useLevel N) = kernel h v (useLevel N) := by
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  exact Finset.prod_congr rfl (fun b _ => same_numerator s w v h N hh hv b)

lemma div_prod {I : Type} (s : Finset I) (f g : I → PS) (u : PS)
    (h : ∀ i, u ∣ f i-g i) : u ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have e (a b c d : PS) : a*b-c*d = (a-c)*b + c*(b-d) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (h i) _) (dvd_mul_of_dvd_right ih _)

lemma level_div (N k : ℕ) : y (N+1) ∣ useLevel (N+1) k - useLevel N k := by
  rcases lt_trichotomy k (N+1) with lt|rfl|gt
  · simp [useLevel,lt.le,Nat.le_of_lt_succ lt]
  · simpa [useLevel] using numerator (N+1)
  · simp [useLevel,not_le.mpr gt,not_le.mpr (show N<k by omega)]

lemma div_kernel (h N : ℕ) (w : Positions j → ℕ) :
    y (N+1) ∣ kernel h w (useLevel (N+1)) - kernel h w (useLevel N) := by
  rw [kernel,kernel,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro s _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (div_prod _ _ _ _ (fun i => level_div _ _)) _

lemma constant_kernel (h : ℕ) (w : Positions j → ℕ) :
    kernel h w (fun _ => 1) = cumulant j h := by
  have bounds : ∀ s ∈ (Finset.univ : Finset (Split j)),
      number _ s ∈ Finset.range (j+2) := by
    intro s _
    have e := number_le _ s
    simp only [Positions,Fintype.card_option,Fintype.card_fin] at e
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le e)
  rw [kernel,←Finset.sum_fiberwise_of_maps_to bounds,cumulant]
  apply Finset.sum_congr rfl
  intro q _
  have e : (Finset.univ.filter (fun s : Split j => number _ s=q)).card =
      Nat.stirlingSecond (j+1) q := by
    rw [←Fintype.card_subtype]
    simpa [Positions] using card_partitions (Positions j) q
  let c := MvPowerSeries.C (mu q) * (1+y h)^q
  calc
    _ = ∑ _s ∈ Finset.univ.filter (fun s : Split j => number _ s=q), c := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [(Finset.mem_filter.mp hs).2,c]
    _ = _ := by
      rw [Finset.sum_const,e,nsmul_eq_mul,map_mul,map_natCast,mul_assoc]

lemma no_level (w : Positions j → ℕ) (hw : ∀ i, 0<w i) {h N : ℕ} (le : N≤h) :
    kernel h w (useLevel N) = cumulant j h := by
  rw [←constant_kernel h w]
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  have pos := mass_pos s w hw b
  rw [useLevel,ite_eq_right (by omega)]

lemma saturated (w : Positions j → ℕ) {h N : ℕ} (le : h+∑ i, w i ≤ N) :
    kernel h w (useLevel N) = kernel h w Y := by
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  have hm : mass s w b ≤ ∑ i, w i := by
    apply Finset.sum_le_sum
    intro i _
    split <;> simp
  rw [useLevel,ite_eq_left (by omega)]

end D7.Cutoff
