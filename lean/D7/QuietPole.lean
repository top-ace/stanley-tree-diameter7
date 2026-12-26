import D7.QuietOne
import D7.SinglePrepared

/-! # A moving centre pole in the two-state edge comparison -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk D7.Zero Single
open RowRec (AtValue at_literal at_var at_poly at_zero at_sum)

def residueAt (b k : Kind) : LabelField :=
  if scalar b k=1 then (k.1:LabelField)⁻¹ else 0

lemma at_weight (b k : Kind) :
    AtValue 0 (edgeWeight (scaleY b) (scaleZ b) k) (scalar b k) := by
  rw [scale_form]
  simpa [scalePoly] using at_poly 0 (scalePoly b k)

lemma at_share (b k : Kind) (h : scalar b k≠1) :
    AtValue 0 (typeShare (scaleY b) (scaleZ b) k) (response (scalar b k)) := by
  have e := at_weight b k
  exact e.div (e.sub (RowRec.at_one _)) (sub_ne_zero.mpr h)

lemma at_residue (b k : Kind) (hk : 0<k.1) :
    AtValue 0 (formalY*typeShare (scaleY b) (scaleZ b) k) (residueAt b k) := by
  let _ := label_char_zero
  by_cases h : scalar b k=1
  · have hx : formalY≠0 := varY_ne _
    let q := localFactor LabelField k.1
    have hq : eval 0 q=(k.1:LabelField) := by
      rw [←coeff_zero_eq_eval_zero]
      simp [q,localFactor,coeff_divX,coeff_one_add_X_pow,coeff_one]
    have hn : eval 0 q≠0 := hq.symm ▸ (Nat.cast_ne_zero.mpr hk.ne' : (k.1:LabelField)≠0)
    have e : edgeWeight (scaleY b) (scaleZ b) k-1=embedY LabelField q*formalY := by
      unfold q
      rw [scale_form,scalePoly,h,map_one,one_mul,formalY,varY,←map_mul,local_mul,map_sub,map_one]
    have f := (at_weight b k).div (at_poly 0 q) hn
    rw [h,hq,one_div] at f
    rw [residueAt,ite_eq_left h,typeShare,response,e,mul_comm (embedY LabelField q),
      ←mul_div_assoc,mul_div_mul_left _ _ hx]
    exact f
  rw [residueAt,ite_eq_right h]
  simpa only [formalY,zero_mul] using (at_var (0:LabelField)).mul (at_share b k h)

lemma scalar_ne_one (b k : Kind) (h : b.1*k.2≠b.2*k.1) : scalar b k≠1 := by
  intro eq
  apply h
  rw [scalar,scaleA,scaleB,inv_pow,←pow_mul,←pow_mul,inv_mul_eq_one₀
    (pow_ne_zero (b.2*k.1) (show formalZ≠0 from varY_ne _))] at eq
  exact (independent_powers ℚ) eq.symm

lemma residue_diff (b k : Kind) (hb : 0<b.1) (h : b.2≠k.2) :
    residueAt b b ≠ residueAt b k := by
  let _ := label_char_zero
  rw [residueAt,main_scalar,ite_eq_left rfl,residueAt]
  split
  next eq =>
    intro r
    have d : b.1=k.1 := Nat.cast_injective (inv_injective r)
    apply scalar_ne_one b k _ eq
    rw [←d,mul_comm b.2]
    exact fun he => h (Nat.eq_of_mul_eq_mul_left hb he.symm)
  exact inv_ne_zero (Nat.cast_ne_zero.mpr hb.ne')

end D7.Quiet
