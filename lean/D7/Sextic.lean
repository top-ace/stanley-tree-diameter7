import D7.Pencils

/-!
# The monic square of degree six

The last two coefficient obstructions are coprime. An explicit
integer Bezout calculation gives an independent certificate over Q.
-/

noncomputable section
open Polynomial
namespace D7.Low

def six (a b c d e f : ℚ) : Poly :=
  C a + X * (C b + X * (C c + X * (C d + X * (C e + X * (C f + X)))))

def D₆ (t : ℚ) := six (1+6*t) (6+15*t) (15+20*t) (20+15*t) (15+6*t) (6+t)

lemma normalization₆ (t : ℚ) :
    X * D₆ t = lin 1^6 * lin t - C t ∧ X * N₄ t = lin 1^2 * lin t - C t := by
  refine ⟨?_,(normalization₄ t).2⟩
  simp [D₆, six, lin, map_ofNat]
  ring

lemma horner_inj {a b : ℚ} {f g : Poly} (h : C a + X*f = C b + X*g) :
    a=b ∧ f=g := by
  have hab : a=b := by simpa using congrArg (fun k : Poly => k.coeff 0) h
  rw [hab] at h
  exact ⟨hab,mul_left_cancel₀ X_ne_zero (add_left_cancel h)⟩

def firstPoly (t : ℚ) := t^5-52*t^4+256*t^3-544*t^2+704*t-512
def secondPoly (t : ℚ) := -3*t^4+16*t^3-36*t^2+48*t-32

theorem bezout (t : ℚ) :
    (-9*t^3-45*t^2+64*t-324)*firstPoly t +
    (-3*t^4+125*t^3+736*t^2-1048*t+4736)*secondPoly t = 14336 := by
  unfold firstPoly secondPoly
  ring

def cRoot (t : ℚ) := (t+6)/2
def bRoot (t : ℚ) := (-t^2/4+3*t+6)/2
def aRoot (t : ℚ) := 1+3*t/2-3*t^2/8+t^3/16

lemma square_high {t a b c : ℚ}
    (h3 : 2*a+2*b*c = 20+15*t) (h4 : 2*b+c^2 = 15+6*t) (h5 : 2*c = 6+t) :
    a = aRoot t ∧ b = bRoot t ∧ c = cRoot t := by
  have ec : c=cRoot t := by unfold cRoot; linarith
  rw [ec] at h4 h3
  have eb : b=bRoot t := by
    unfold cRoot at h4
    unfold bRoot
    linarith
  rw [eb] at h3
  unfold cRoot bRoot at h3
  refine ⟨?_,eb,ec⟩
  unfold aRoot
  linarith

lemma obstructions (t : ℚ) :
    let a := aRoot t
    let b := bRoot t
    let c := cRoot t
    let k := b^2+2*a*c-(15+20*t)
    256*(a^2-(1+6*t+k*(1+2*t))) = t*firstPoly t ∧
    32*(2*a*b-(6+15*t+k*(2+t))) = t*secondPoly t := by
  dsimp only [aRoot,bRoot,cRoot,firstPoly,secondPoly]
  constructor <;> ring

theorem exclude_sextic (t a b c k : ℚ) (ht : t ≠ 0)
    (hp : cubic a b c ^ 2 = D₆ t + C k * N₄ t) : False := by
  have hs : cubic a b c ^ 2 =
      six (a^2) (2*a*b) (b^2+2*a*c) (2*a+2*b*c) (2*b+c^2) (2*c) := by
    simp [cubic,six,map_ofNat]
    ring
  have hd : D₆ t + C k * N₄ t =
      six (1+6*t+k*(1+2*t)) (6+15*t+k*(2+t)) (15+20*t+k)
        (20+15*t) (15+6*t) (6+t) := by
    simp [D₆,six,N₄,quad,map_ofNat]
    ring
  rw [hs,hd] at hp
  unfold six at hp
  obtain ⟨h0,e⟩ := horner_inj hp
  obtain ⟨h1,e⟩ := horner_inj e
  obtain ⟨h2,e⟩ := horner_inj e
  obtain ⟨h3,e⟩ := horner_inj e
  obtain ⟨h4,e⟩ := horner_inj e
  have h5 := Polynomial.C_injective (add_right_cancel e)
  obtain ⟨rfl,rfl,rfl⟩ := square_high h3 h4 h5
  have hk : bRoot t^2+2*aRoot t*cRoot t-(15+20*t) = k := by linarith
  have h := obstructions t
  dsimp only at h
  rw [hk,h0,h1,sub_self,sub_self,mul_zero,mul_zero] at h
  have f := (mul_eq_zero.mp h.1.symm).resolve_left ht
  have g := (mul_eq_zero.mp h.2.symm).resolve_left ht
  have cert := bezout t
  rw [f,g] at cert
  norm_num at cert

/-- All three other sizes are allowed to be arbitrary rationals. -/
theorem exclude_three_sixes (t x y z k : ℚ) (ht : 0<t)
    (hp : (lin x * lin y * lin z)^2 = D₆ t + C k * N₄ t) : False := by
  have eq : lin x * lin y * lin z = cubic (x*y*z) (x*y+y*z+x*z) (x+y+z) := by
    simp [cubic,lin]
    ring
  rw [eq] at hp
  exact exclude_sextic _ _ _ _ _ ht.ne' hp

end D7.Low
