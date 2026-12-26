import D7.ZeroPureShort
import D7.PositiveIncidence

/-!
# The independent-moment specialization on mixed sides

Use the unrestricted functional on actual cut tables. Its ordinary
part is evaluated near the point s, with displacement ε(1+s x).
Its special part is s times evaluation at zero. The total mass is
1+s, so the edge step at an ordinary point is −1+ε(1+s x).
No division by the parameter or interpolation is used.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {A B : Type} [CommRing A] [CommRing B]

def Leading (t : A) (σ : A →+* B) (p : A) (n : ℕ) (b : B) : Prop :=
  ∃ q : A, p = t^n * q ∧ σ q = b

variable {t : A} {σ : A →+* B} {p q : A} {m n : ℕ} {u v : B}

lemma leading_zero (t : A) (σ : A →+* B) (p : A) :
    Leading t σ p 0 (σ p) := ⟨p,by simp,rfl⟩

lemma Leading.add (hp : Leading t σ p n u) (hq : Leading t σ q n v) :
    Leading t σ (p+q) n (u+v) := by
  obtain ⟨a,rfl,rfl⟩ := hp
  obtain ⟨b,rfl,rfl⟩ := hq
  exact ⟨a+b,mul_add _ _ _ |>.symm,map_add _ _ _⟩

lemma Leading.sub (hp : Leading t σ p n u) (hq : Leading t σ q n v) :
    Leading t σ (p-q) n (u-v) := by
  obtain ⟨a,rfl,rfl⟩ := hp
  obtain ⟨b,rfl,rfl⟩ := hq
  exact ⟨a-b,mul_sub _ _ _ |>.symm,map_sub _ _ _⟩

lemma Leading.mul (hp : Leading t σ p n u) (hq : Leading t σ q m v) :
    Leading t σ (p*q) (n+m) (u*v) := by
  obtain ⟨a,rfl,rfl⟩ := hp
  obtain ⟨b,rfl,rfl⟩ := hq
  exact ⟨a*b,by rw [pow_add];ring,map_mul _ _ _⟩

lemma Leading.left (hp : Leading t σ p n u) (a : A) :
    Leading t σ (a*p) n (σ a*u) := by
  simpa only [zero_add] using (leading_zero t σ a).mul hp

lemma Leading.right (hp : Leading t σ p n u) (a : A) :
    Leading t σ (p*a) n (u*σ a) := hp.mul (leading_zero t σ a)

lemma Leading.forget (hp : Leading t σ p n u) (hn : 0<n) (ht : σ t=0) : σ p = 0 := by
  obtain ⟨a,rfl,_⟩ := hp
  rw [map_mul,map_pow,ht,zero_pow hn.ne',zero_mul]

lemma Leading.unique [IsDomain A] (ht : t ≠ 0) (hp : Leading t σ p n u)
    (hq : Leading t σ p n v) : u=v := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  exact congrArg σ (mul_left_cancel₀ (pow_ne_zero n ht) (ha.symm.trans hb))

variable {K : Type} [CommRing K]

abbrev Outer (K : Type) [CommRing K] := Polynomial (Polynomial K)

def dropE (K : Type) [CommRing K] : Polynomial K →+* K := evalRingHom 0
def dropEx (K : Type) [CommRing K] : Outer K →+* Polynomial K := mapRingHom (dropE K)

abbrev ScalarLead (P : Polynomial K) (n : ℕ) (v : K) := Leading X (dropE K) P n v
abbrev SeriesLead (P : Outer K) (n : ℕ) (v : Polynomial K) :=
  Leading (C X) (dropEx K) P n v

@[simp] lemma dropE_X : dropE K X = 0 := eval_X
@[simp] lemma dropE_C (v : K) : dropE K (C v) = v := eval_C
@[simp] lemma dropEx_X : dropEx K X = X := Polynomial.map_X _
@[simp] lemma dropEx_C (p : Polynomial K) : dropEx K (C p) = C (dropE K p) := Polynomial.map_C _

lemma lift_scalar {P : Polynomial K} {v : K} (h : ScalarLead P n v) :
    SeriesLead (C P) n (C v) := by
  obtain ⟨q,rfl,rfl⟩ := h
  exact ⟨C q,by rw [map_mul,map_pow],dropEx_C _⟩

def unitMoments (μ : ℕ → K) := μ 0 = 1 ∧ μ 1 = 0

def lifted (μ : ℕ → K) := Hub.functional (C ∘ μ)

lemma lifted_drop (μ : ℕ → K) (p : Outer K) :
    dropE K (lifted μ p) = Hub.functional μ (dropEx K p) :=
  Hub.natural _ _ _ (fun _ => dropE_C _) _

lemma lift_close (μ : ℕ → K) {P : Outer K} {v : Polynomial K} (h : SeriesLead P n v) :
    ScalarLead (lifted μ P) n (Hub.functional μ v) := by
  obtain ⟨q,rfl,rfl⟩ := h
  refine ⟨lifted μ q,?_,lifted_drop _ _⟩
  rw [←map_pow,Hub.scalar]

variable (s : K) (μ : ℕ → K)

def displacementX : Outer K := 1+C (C s)*X
def centreX : Outer K := C (C s)+C X*displacementX s
def substitute : Outer K →ₐ[Polynomial K] Outer K := aeval (centreX s)
def special (K : Type) [CommRing K] : Outer K →ₐ[Polynomial K] Polynomial K := aeval 0

def freeFunctional : Outer K →ₗ[Polynomial K] Polynomial K :=
  C s • (special K).toLinearMap + (lifted μ).comp (substitute s).toLinearMap

lemma free_apply (p : Outer K) :
    freeFunctional s μ p = C s * special K p + lifted μ (substitute s p) := rfl

@[simp] lemma special_C (p : Polynomial K) : special K (C p) = p := by
  rw [special,aeval_C]
  rfl

@[simp] lemma special_X : special K X = 0 := aeval_X _

@[simp] lemma substitute_C (p : Polynomial K) : substitute s (C p) = C p := aeval_C _ _

@[simp] lemma substitute_X : substitute s X = centreX s := aeval_X _

lemma free_mass (hm : unitMoments μ) : freeFunctional s μ 1 = C s + 1 := by
  have e : lifted μ 1 = 1 := by
    simpa [lifted,hm.1] using Hub.on_power (C ∘ μ) 0
  rw [free_apply,map_one,map_one,e,mul_one]

lemma free_special_step (hm : unitMoments μ) :
    special K (Hub.step (freeFunctional s μ)) = -(C s+1) := by
  simp [Hub.step,free_mass s μ hm]

lemma free_ordinary_step (hm : unitMoments μ) :
    substitute s (Hub.step (freeFunctional s μ)) = C X * displacementX s - 1 := by
  simp [Hub.step,free_mass s μ hm,centreX]

lemma free_special_branch (hm : unitMoments μ) (p : Outer K) :
    special K (Hub.branch (freeFunctional s μ) p) = lifted μ (substitute s p) - special K p := by
  rw [Hub.branch,map_add,special_C,map_mul,free_special_step s μ hm,free_apply]
  ring

lemma free_ordinary_branch (hm : unitMoments μ) (p : Outer K) :
    substitute s (Hub.branch (freeFunctional s μ) p) =
      C (C s * special K p) + C (lifted μ (substitute s p)) +
      (C X * displacementX s - 1) * substitute s p := by
  rw [Hub.branch,map_add,substitute_C,map_mul,free_ordinary_step s μ hm,free_apply,map_add]

end D7.Zero
