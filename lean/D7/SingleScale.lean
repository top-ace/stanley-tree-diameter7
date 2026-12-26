import D7.SingleVariance

/-! # Rational coordinates centred at the pole of a specified kind -/
noncomputable section
open Polynomial hiding degree
namespace D7.Single
open Trunk D7.Zero

def scaleA (b : Kind) := (formalZ^b.2)⁻¹
def scaleB (b : Kind) := formalZ^b.1
def scaleY (b : Kind) := constY (scaleA b)*(1+varY LabelField)
def scaleZ (b : Kind) := constY (scaleB b)
def scalar (b k : Kind) := scaleA b ^ k.1 * scaleB b ^ k.2
def scalePoly (b k : Kind) : RecordPoly := C (scalar b k)*(1+X)^k.1

lemma scale_form (b k : Kind) :
    edgeWeight (scaleY b) (scaleZ b) k=embedY LabelField (scalePoly b k) := by
  simp only [edgeWeight,scaleY,scaleZ,scalePoly,scalar,constY,varY,map_mul,map_add,map_one,
    map_pow,mul_pow]
  ring

lemma scalar_ne (b k : Kind) : scalar b k≠0 := by
  have h : formalZ≠0 := varY_ne _
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ h)))
    (pow_ne_zero _ (pow_ne_zero _ h))

lemma main_scalar (b : Kind) : scalar b b=1 := by
  rw [scalar,scaleA,scaleB,inv_pow,←pow_mul,←pow_mul,mul_comm b.2]
  exact inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from varY_ne _))

lemma scale_jet (b k : Kind) :
    Ratio (edgeWeight (scaleY b) (scaleZ b) k) (scalar b k) (scalar b k*k.1) := by
  rw [scale_form]
  simpa [scalePoly,coeff_one_add_X_pow] using polynomial_ratio (scalePoly b k)

lemma scaleY_ne (b : Kind) : scaleY b≠0 ∧ scaleY b≠scaleZ b := by
  have h := scale_jet b (1,0)
  simp only [edgeWeight,pow_one,pow_zero,mul_one,Nat.cast_one] at h
  exact ⟨fun e => scalar_ne b (1,0) (h.unique (e.symm ▸ zero_ratio _)).1,
    fun e => scalar_ne b (1,0) (h.unique (show Ratio (scaleY b) (scaleB b) 0 from by rw [e];exact fixed_ratio _)).2⟩

lemma scale_regular {b : Kind} (hb : 0<b.1) : regularEdge (scaleY b) (scaleZ b) := by
  let _ := label_char_zero
  intro p i hp
  change edgeWeight (scaleY b) (scaleZ b) (p,i)≠1
  intro he
  have h := scale_jet b (p,i)
  rw [he] at h
  have k := h.unique (show Ratio (1:JointField) 1 0 by simpa [constY] using fixed_ratio (1:LabelField))
  have pz : (p:LabelField)=0 := (mul_eq_zero.mp k.2).resolve_left (scalar_ne _ _)
  have e : p=0 := Nat.cast_eq_zero.mp pz
  subst p
  have f := k.1
  simp only [scalar,pow_zero,one_mul,scaleB,←pow_mul] at f
  have g := independent_powers ℚ (show formalZ^(b.1*i)=formalZ^0 by rw [f,pow_zero])
  exact (Nat.mul_pos hb (by omega : 0 < i)).ne' g

end D7.Single
