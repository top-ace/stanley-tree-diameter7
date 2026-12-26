import D7.SeriesTransfer

/-! # Joined products start one order later, also at order zero -/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk Deck

variable {R : Type} [CommRing R]

lemma total_scale (A : Bag) (F : ℕ → Row → R) (r : R) :
    total A (fun h c => r*F h c)=r*total A F := by
  induction A using Multiset.induction_on with
  | empty => simp [total]
  | cons a A ih => rw [total_cons,total_cons,ih,mul_add]

def openPool (A : Bag) (g : ℕ → Row → R⟦X⟧) := pool A (fun h => join (g h))

lemma open_D (A : Bag) (g : ℕ → Row → R⟦X⟧) :
    D (openPool A g)=X*total A (fun h => rate (g h)) := by
  rw [openPool,pool_D (fun i => join_unit (g i)),←total_scale]
  simp only [join_D]

lemma open_const (A : Bag) (g : ℕ → Row → R⟦X⟧) :
    constantCoeff (openPool A g)=1 := pool_const (fun _ => join_unit _) A

variable {g : ℕ → Row → R⟦X⟧} {A B : Bag} {j : ℕ}

lemma rate_total (reg : ∀ h, Regular (g h)) (j : ℕ) (A : Bag) :
    total (slice j A) (fun h => top (rate (g h)))=
      (j+1:R)*total (slice j A) (fun h => top (g h)) := by
  rw [←total_scale]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a ha
  obtain ⟨b,_,_,_,h⟩ := picked ha
  simpa only [h] using rate_top (reg a.1) a.2

theorem join_transfer [IsDomain R] [CharZero R] (reg : ∀ i, Regular (g i)) (e : Below j A B) :
    X^(j+1) ∣ openPool A g-openPool B g ∧
    coeff (j+1) (openPool A g-openPool B g) =
      delta (slice j A) (slice j B) (fun i => top (g i)) := by
  have t := transfer (F:=fun i => rate (g i)) (fun i => (reg i).rate) e
  have d : X^(j+1) ∣ D (openPool A g)-D (openPool B g) := by
    rw [pow_succ',open_D,open_D,←mul_sub]
    exact mul_dvd_mul (dvd_refl _) t.1
  have s := D_low (open_const A g) (open_const B g) d
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j) : ((j+1:ℕ):R)≠0)
  rw [D_coeff (open_const A g) (open_const B g) s d,open_D,open_D,←mul_sub,
    mul_comm X,←pow_one (X:R⟦X⟧),coeff_mul_X_pow,t.2,rate_total reg,rate_total reg,
    Nat.cast_succ,delta,mul_sub]

end D7.FD
