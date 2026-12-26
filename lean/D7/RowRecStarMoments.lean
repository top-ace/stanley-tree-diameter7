import D7.RowRecStarOuter

/-!
# Agreement of the shifted dark product

Every occurrence of a terminal polynomial carries an extra X.
Thus moments known below the row count give the product through
the row count. The companion result star_moments recovers all rows
once the unshifted sum is also fixed there.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open D7.Zero (terminalSeries)

def terminalList (z : ℚ) (A : Side) := A.map (terminalSeries 1 z)

lemma power_sum_sample (z : ℚ) (A : Side) (j n : ℕ) :
    (outerMoment (terminalList z A) j).coeff n=sampleCoeff A z j n [] := by
  rw [sample_empty,outerMoment,terminalList,Multiset.map_map]
  rfl

lemma terminal_low {A U : Side} (z : ℚ) (j : ℕ) (h : Agree A U A.card) :
    X^A.card ∣ outerMoment (terminalList z A) j - outerMoment (terminalList z U) j := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub,power_sum_sample,power_sum_sample,h.low_sample _ _ _ _ (by simpa using hn),sub_self]

def affineOuter (a : Poly) (L : Multiset Poly) := L.map fun p => X*p+a

lemma outer_cons (p : Poly) (L : Multiset Poly) (j : ℕ) :
    outerMoment (p ::ₘ L) j = p^j+outerMoment L j := by simp [outerMoment]

lemma affine_power (a : Poly) (L : Multiset Poly) (j : ℕ) :
    outerMoment (affineOuter a L) j =
      ∑ i∈Finset.range (j+1), a^(j-i)*(j.choose i:Poly) * (X^i * outerMoment L i) := by
  induction L using Multiset.induction_on with
  | empty => simp [affineOuter,outerMoment]
  | cons p L ih =>
    rw [affineOuter,Multiset.map_cons,outer_cons,←affineOuter,ih,add_pow]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [outer_cons,mul_pow]
    ring

lemma affine_change {L M : Multiset Poly} {q : ℕ} (e : L.card=M.card)
    (h : ∀ j, X^q ∣ outerMoment L j - outerMoment M j) (a : Poly) (j : ℕ) :
    X^(q+1) ∣ outerMoment (affineOuter a L) j - outerMoment (affineOuter a M) j := by
  rw [affine_power,affine_power,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [←mul_sub,←mul_sub]
  apply dvd_mul_of_dvd_right
  rcases eq_or_ne i 0 with rfl|hi
  · have v : outerMoment L 0=outerMoment M 0 := by simp [outerMoment,Multiset.map_const',e]
    rw [v,sub_self,mul_zero];exact dvd_zero _
  rw [add_comm,pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (Nat.pos_of_ne_zero hi)) (h i)

theorem star_darks (z : ℚ) (a : Poly) (A U : Side) (eq : A.card=U.card) (_q : 2≤A.card)
    (h : G labels A=G labels U) :
    X^(A.card+1) ∣ (A.map fun c => X * terminalSeries 1 z c + a).prod -
      (U.map fun c => X * terminalSeries 1 z c + a).prod := by
  have k : (terminalList z A).card=(terminalList z U).card := by simp [terminalList,eq]
  have l := G_entries rfl eq.symm h
  have p := outer_product_congr (by simp only [affineOuter,Multiset.card_map,k])
    (affine_change k (fun j => terminal_low z j l) a)
  simpa only [affineOuter,terminalList,Multiset.map_map,Function.comp_def] using p

end D7.RowRec
