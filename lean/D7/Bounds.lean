import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Basic

/-!
# Arithmetic of the multiplicity bounds

These lemmas start with the counting inequalities. In particular they
do not assume independence of arbitrary columns in the two-side sum.
-/

namespace D7.Bounds

/-- Costs from the groups left after eliminating the smaller multiplicities. -/
theorem high_orders {h d : ℕ} (hh : 5 ≤ h) (hd : 1 ≤ d)
    (cost : (h-2) * (d-d/h) ≤ h+d-1) :
    d < h ∧ d ≤ 2 ∧ (6 ≤ h → d=1) ∧ d+2 < h ∧ h+d < 2*h-2 := by
  have hlo : 5*(d/h) ≤ d := calc
    _ ≤ h*(d/h) := Nat.mul_le_mul_right _ hh
    _ ≤ d := Nat.mul_div_le _ _
  have first := Nat.mul_le_mul_right (d-d/h) (show 3 ≤ h-2 by omega)
  have lt : d<h := by omega
  rw [Nat.div_eq_of_lt lt, Nat.sub_zero] at cost
  have d2 : d≤2 := by
    by_contra! he
    have step := Nat.mul_le_mul_left (h-3) he
    have eq : (h-2)*d=(h-3)*d+d := by
      rw [show h-2=h-3+1 by omega, add_mul, one_mul]
    omega
  have d1 : 6≤h → d=1 := by
    intro h6
    by_contra hn
    have : d=2 := by omega
    rw [this] at cost
    omega
  exact ⟨lt,d2,d1,by omega,by omega⟩

/-- The triple allowance in order two is used only on the initial positions. -/
theorem order_two {m ρ t j : ℕ} (hm : 3≤m) (hj : j≤m-1)
    (triple : t≤ρ+1)
    (both : 2*(m-1)+2*j+ρ ≤ 2*m+t)
    (second : 2*(m-1-j)+ρ ≤ m+t) :
    j ≤ 1 ∧ m ≤ 5 ∧ (j=0 → m≤3) ∧ (m=5 → 5 < 7+ρ-t) := by
  omega

/-- An occupied position costs at least two extra units beyond order h. -/
theorem orders_three_four {m h ρ j : ℕ} (hh : h=3 ∨ h=4)
    (hm : h<m) (hρ : 1≤ρ) (hj : j≤m-h+1)
    (both : 2*(m-h+1)+h*j+ρ ≤ 2*m)
    (second : 2*(m-h+1-j)+ρ ≤ m) :
    j ≤ 1 ∧ m ≤ 2*h-1 ∧ (h=3 → m≤5) ∧ (h=4 → m≤7) := by
  rcases hh with rfl | rfl <;> omega

/-- For identical profiles, two surviving vanishing orders leave two
possible degree deficits, one of them confined to three doubled sizes. -/
theorem equal_profiles {d j l s : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l) (hj : j≤l)
    (hs : d+1 ≤ s) (cost : s*l ≤ j+l+d) :
    (d=1 ∧ l-1≤j ∧ s=2) ∨ (d=2 ∧ j=2 ∧ l=2 ∧ s=3) := by
  have h : d*l≤j+d := by
    have h0 := Nat.mul_le_mul_right l hs
    rw [add_mul,one_mul] at h0
    omega
  by_cases hd1 : d=1
  · left
    rw [hd1,one_mul] at h
    have hs3 : s≤2 := by
      by_contra! h3
      have h4 := Nat.mul_le_mul_right l h3
      omega
    omega
  · right
    have hd2 : 2≤d := by omega
    have low : 2*l+d≤d*l+2 := by
      nlinarith [Nat.mul_le_mul hd2 hl]
    have el : l=2 := by omega
    rw [el] at cost h
    omega

/-- The remaining exponent after cancelling the simple pole at the first
coordinate is two. The second derivative supplies the other s-2 powers. -/
theorem residue_scaling {M : Type*} [CommMonoid M] (t : M) {i j s : ℕ}
    (hi : 2≤i) (hj : 2≤j) (hs : 2≤s) :
    t^(i+j-2) * t^(s-2) = t^s * t^(i-2) * t^(j-2) := by
  simp only [←pow_add]
  congr 1
  omega

end D7.Bounds
