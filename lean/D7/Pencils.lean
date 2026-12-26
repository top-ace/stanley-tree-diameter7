import D7.Quadratic

/-!
# Cubic and quartic denominators

For these two profiles the pencil identity implies that the remainder
of the cube of the numerator is proportional to a monic square.
We prove the polynomial divisions and rule the squares out over Q.
-/

noncomputable section
open Polynomial
namespace D7.Low

def D₃ (t : ℚ) := cubic (3*t+1) (3*t+3) (t+3)
def D₄ (t : ℚ) := quart (4*t+1) (6*t+4) (4*t+6) (t+4)
def N₃ (t : ℚ) := lin (t+1)
def N₄ (t : ℚ) := quad (2*t+1) (2+t)

def rem₃ (t : ℚ) : Poly := C t * (C (t*(t+3)) + X * (C (3*t+3) + X * C 2))
def rem₄ (t : ℚ) : Poly :=
  C t * (C (4*t^2-5*t-2) + X * (C (6*t^2-5) +
    X * (C (2*t^2+5*t-4) + X * C (2*t-1))))

theorem normalization₃ (t : ℚ) :
    X * D₃ t = lin 1^3 * lin t - C t ∧ X * N₃ t = lin 1 * lin t - C t := by
  simp [D₃, cubic, N₃, lin, map_ofNat]
  constructor <;> ring

theorem normalization₄ (t : ℚ) :
    X * D₄ t = lin 1^4 * lin t - C t ∧ X * N₄ t = lin 1^2 * lin t - C t := by
  simp [D₄, quart, N₄, quad, lin, map_ofNat]
  constructor <;> ring

theorem division₃ (t : ℚ) : N₃ t ^ 3 = D₃ t + rem₃ t := by
  simp [N₃,lin,D₃,cubic,rem₃,map_ofNat]
  ring

theorem division₄ (t : ℚ) :
    N₄ t ^ 3 = D₄ t * quad (t^2+4*t+1) (2*t+2) + rem₄ t := by
  simp [N₄,quad,D₄,quart,rem₄,map_ofNat]
  ring

lemma square_condition {D U N Q T R : Poly} {b c w : ℚ}
    (hQ : D ∣ Q - C b) (hp : U = D + C c * N)
    (hq : Q * lin w^2 = U^3) (hr : N^3 = D*T+R)
    (hd : (C c^3 * R - C b * lin w^2).natDegree < D.natDegree) :
    C c^3 * R = C b * lin w^2 := by
  have H := residue_power 3 hQ hp hq
  rw [hr, mul_add, add_sub_assoc, dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right D T) _)] at H
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt H hd)

lemma square_coeff (b w : ℚ) :
    C b * lin w^2 = C (b*w^2) + X * (C (2*b*w) + X * C b) := by
  simp [lin,map_ofNat]
  ring

/-- Three copies of the distinguished size and a spare position. -/
theorem exclude_cubic (x t w c b : ℚ) (hx : 0 < x) (ht : 0 < t) (hc : c ≠ 0)
    (hp : lin x * lin w^2 = D₃ t + C c * N₃ t)
    (hQ : D₃ t ∣ lin x^3 * lin w^4 - C b) : False := by
  have hquot : lin x^3 * lin w^4 * lin w^2 = (lin x * lin w^2)^3 := by ring
  have h := square_condition hQ hp hquot
    (show N₃ t ^ 3 = D₃ t * 1 + rem₃ t by simpa using division₃ t) (by
      have hdeg : (D₃ t).natDegree = 3 := by unfold D₃ cubic; compute_degree!
      rw [hdeg]
      unfold rem₃ lin
      compute_degree!)
  rw [square_coeff] at h
  have a0 : c^3 * (t * (t*(t+3))) = b*w^2 := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 0) h
  have a1 : c^3 * (t * (3*t+3)) = 2*b*w := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 1) h
  have a2 : c^3 * (t * 2) = b := by
    simpa [rem₃, ← map_pow] using congrArg (fun f : Poly => f.coeff 2) h
  rw [← a2] at a0 a1
  have nz : c^3*t ≠ 0 := mul_ne_zero (pow_ne_zero _ hc) ht.ne'
  have b0 : t*(t+3) = 2*w^2 := by
    apply mul_left_cancel₀ nz
    linear_combination a0
  have b1 : 3*t+3 = 4*w := by
    apply mul_left_cancel₀ nz
    linear_combination a1
  have eq : (t-3)^2=0 := by
    linear_combination -8*b0 + (3*t+3+4*w)*b1
  have e : x+2*w=t+3 := by
    have hl : (lin x * lin w^2).coeff 2 = x+2*w := by
      rw [show lin x * lin w^2 = cubic (x*w^2) (2*w*x+w^2) (x+2*w) by
        simp [lin,cubic,map_ofNat]; ring]
      norm_num only [cubic, coeff_add, coeff_X_mul, coeff_X_mul_zero, coeff_C]
      simp
    rw [← hl, hp]
    norm_num only [D₃, N₃, cubic, lin, coeff_add, coeff_X_mul, coeff_X_mul_zero, coeff_C_mul, coeff_C, coeff_X]
    simp
  linarith [sq_eq_zero_iff.mp eq]

/-- Four copies of the distinguished size and a spare position. -/
theorem exclude_quartic (t w c b : ℚ) (ht : 0 < t) (hc : c ≠ 0) (U Q : Poly)
    (hp : U = D₄ t + C c * N₄ t) (hQ : D₄ t ∣ Q - C b)
    (hq : Q * lin w^2 = U^3) : False := by
  have h := square_condition hQ hp hq (division₄ t) (by
    have hdeg : (D₄ t).natDegree = 4 := by unfold D₄ quart; compute_degree!
    rw [hdeg]
    unfold rem₄ lin
    compute_degree!)
  rw [square_coeff] at h
  have h3 : c^3 * (t * (2*t-1)) = 0 := by
    simpa [rem₄, ← map_pow] using congrArg (fun f : Poly => f.coeff 3) h
  have hhalf : t=1/2 := by
    linarith [(mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hc))).resolve_left ht.ne']
  rw [hhalf] at h
  have h0 := congrArg (fun f : Poly => f.coeff 0) h
  have h1 := congrArg (fun f : Poly => f.coeff 1) h
  have h2 := congrArg (fun f : Poly => f.coeff 2) h
  norm_num [rem₄, ← map_pow] at h0 h1 h2
  have hsq : (2*b*w)^2 = 4*(b*w^2)*b := by ring
  rw [← h0, ← h1, ← h2] at hsq
  have hzero : c^6 = 0 := by linear_combination (-16/7)*hsq
  exact pow_ne_zero _ hc hzero

end D7.Low
