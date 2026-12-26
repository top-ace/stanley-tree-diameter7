import D7.ZeroBareSolo

/-!
# Removing all irrelevant factors from the endpoint expansion

The parameter x is kept as an indeterminate. Multiplication by
(z-1)^q clears the pole in the part which survives the reversal only
at the singleton boundary. The regular test mass has a known constant,
so the first three coefficients of the residual polynomial agree.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

def emptySwitch (s : Trunk.Side) : ℚ := 0^(direct s).card
def shortSwitch (p : ℕ) : ℚ := 0^(p-1)
def signedPower (q : ℕ) (z : ℚ) := (-1:ℚ)^q * (z-1)^q
def residualKey (q : ℕ) (A z : ℚ) : R :=
  C A * (1+X)^q - C (signedPower q z)

def singletonProbe (q : ℕ) (A z H τ I : ℚ) (l : Row) : R :=
  ((C τ + X*C H)*residualKey q A z + X*C (H*signedPower q z*I)) * terminalSeries 1 z l

def soloProbe (s t : Trunk.Side) (j : Tag) (z : ℚ) :=
  singletonProbe (zeroRows s).card (emptySwitch s) z (z^j.1) (shortSwitch j.2.card)
    (emptySwitch t) j.2

def reversedParam (z : ℚ) : R := C ((z-1)⁻¹) * (1+X)
def leadingSample (z : ℚ) (s t : Trunk.Side) : R := testMass X (C z) (reversedParam z) t s

lemma terminal_sample (x z : ℚ) (c : Row) :
    eval x (terminalSeries 1 z c) = terminalProd x z c := by
  simp [terminalSeries,terminalProd,eval_multiset_prod,Multiset.map_map]

lemma parameter_sample (x z : ℚ) :
    eval x (reversedParam z) = (z-1)⁻¹*(1+x) := by simp [reversedParam]

lemma leading_sample (x z : ℚ) (s t : Trunk.Side) :
    eval x (leadingSample z s t) = testMass x z ((z-1)⁻¹*(1+x)) t s := by
  have k (s : Trunk.Side) :
      eval x (adjustment (reversedParam z) s) = adjustment ((z-1)⁻¹*(1+x)) s := by
    unfold adjustment
    split_ifs <;> simp [eval_mul,eval_pow,parameter_sample]
  simp only [leadingSample,testMass,eval_add,eval_mul,eval_X,k]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,parameter_sample]

variable {s t u v : Trunk.Side} {j k : Tag}

lemma StarSolo.probe_sample (m : StarSolo s t u v j k) (x z : ℚ) (hz : z ≠ 1) :
    eval x (reversedParam z) * eval x (soloProbe s t j z) =
      (z-1)^(zeroRows s).card * rarePart x z ((z-1)⁻¹*(1+x)) t s := by
  have h : (0:ℚ)^j.2.card = 0 := zero_pow m.size.ne'
  have e : (z-1)^(zeroRows s).card * ((z-1)⁻¹*(1+x))^(zeroRows s).card =
      (1+x)^(zeroRows s).card := by
    rw [←mul_pow,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hz),one_mul]
  rw [rarePart,third_empty _ _ m.none,rare_shape,rare_shape,third_shape,soloProbe,
    singletonProbe,residualKey,parameter_sample,eval_mul,terminal_sample]
  simp only [eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_sub,eval_one,m.child,
    State.width_empty m.short,Multiset.card_zero,pow_zero,Multiset.map_singleton,
    Multiset.prod_singleton,m.none,Multiset.map_zero,Multiset.prod_zero,
    flippedLit,topLit,h,emptySwitch,shortSwitch,signedPower]
  linear_combination -((z-1)⁻¹*(1+x)*(0:ℚ)^(direct s).card*
    (0^(j.2.card-1)+x*z^j.1)*terminalProd x z j.2)*e

lemma StarSolo.sample_identity (m : StarSolo s t u v j k) {z : ℚ} (hz : z ≠ 1) :
    C ((z-1)^(zeroRows s).card) * (X^2 * leadingSample z s t) +
      reversedParam z * soloProbe s t j z =
    C ((z-1)^(zeroRows s).card) * (X^2 * leadingSample z u v) +
      reversedParam z * soloProbe u v k z := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro x _
  change eval x _ = eval x _
  simp only [eval_add,eval_mul,eval_X_pow,eval_C,leading_sample]
  rw [m.probe_sample _ _ hz,m.swap.probe_sample _ _ hz,←m.darks,←mul_add,←mul_add]
  apply congrArg (_ * ·)
  exact m.high_value _ _ _ (by rw [←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hz),one_mul])

end D7.Zero
