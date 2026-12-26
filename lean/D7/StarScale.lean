import D7.Hub

/-!
# Star coordinates over a general coefficient ring

Scale the open variable by t before closing. This realizes the same
normalization as dividing the positive moments by t but introduces
no negative powers. Specialization at t=0 will be a ring homomorphism.
-/

noncomputable section
open Polynomial
namespace D7.Hub

variable {R S : Type} [CommRing R] [CommRing S]

def functional (f : ℕ → R) : R[X] →ₗ[R] R :=
  lsum fun i => LinearMap.mulRight R (f i)

lemma on_power (f : ℕ → R) (i : ℕ) : functional f (X^i) = f i := by
  rw [←monomial_one_right_eq_X_pow,functional,lsum_apply,sum_monomial_index]
  · simp
  simp

lemma natural (σ : R →+* S) (f : ℕ → R) (g : ℕ → S) (h : ∀ i, σ (f i)=g i)
    (p : R[X]) : σ (functional f p) = functional g (p.map σ) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial i a =>
    rw [←C_mul_X_pow_eq_monomial,scalar,on_power,map_mul,h]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      scalar,on_power]

variable (t u : R) (y : ℕ → R)

def moments (i : ℕ) : R := if i=0 then t*u else y i
def phi : R[X] →ₗ[R] R := functional (moments t u y)
def psi := phi 0 (0:R) y
def line : R[X] →ₐ[R] R[X] := aeval (C t * X)
def moved : R[X] →ₗ[R] R := (phi t u y).comp (line t).toLinearMap
def edgeVar : R[X] := X - C u

lemma phi_one : phi t u y 1=t*u := by
  simpa [phi,moments] using on_power (moments t u y) 0

lemma phi_power {i : ℕ} (hi : i≠0) : phi t u y (X^i)=y i := by
  rw [phi,on_power,moments,ite_eq_right hi]

lemma line_X : line t X=C t * X := aeval_X _

lemma line_C (a : R) : line t (C a)=C a := aeval_C _ _

lemma apply_moved (p : R[X]) : moved t u y p = phi t u y (line t p) := rfl

lemma moved_step : line t (step (moved t u y)) = C t * edgeVar u := by
  rw [step,map_sub,line_X,line_C,apply_moved,map_one,phi_one,map_mul,edgeVar]
  ring

lemma move_branch (p q : R[X]) (a : R) (h : line t p=C a*q) :
    line t (branch (moved t u y) p)=
      C a * (C (phi t u y q)+ C t * edgeVar u * q) := by
  rw [branch,map_add,line_C,map_mul,moved_step,apply_moved,h,scalar,map_mul]
  ring

def combine (p q : R[X]) : R :=
  phi t u y p * phi t u y q + t * phi t u y (edgeVar u * p * q)

lemma move_pair (p q f g : R[X]) (a b : R) (hp : line t p=C a*f)
    (hq : line t q=C b*g) :
    joined (moved t u y) p q = a*b * combine t u y f g := by
  have hv : line t (step (moved t u y) * p * q)=C (a*b*t)*(edgeVar u*f*g) := by
    rw [map_mul,map_mul,moved_step,hp,hq,map_mul,map_mul]
    ring
  rw [joined,apply_moved,apply_moved,apply_moved,hv,hp,hq,scalar,scalar,scalar,combine]
  ring

lemma natural_phi (σ : R →+* S) (p : R[X]) :
    σ (phi t u y p)=phi (σ t) (σ u) (σ ∘ y) (p.map σ) := by
  apply natural
  intro i
  by_cases h : i=0 <;> simp [moments,h]

lemma kill_t (σ : R →+* S) (h : σ t=0) (p : R[X]) :
    σ (phi t u y p)=psi (σ ∘ y) (p.map σ) := by
  apply natural
  intro i
  by_cases hn : i=0 <;> simp [moments,h,hn]

lemma specialize_pair (σ : R →+* S) (h : σ t=0) (p q : R[X]) :
    σ (combine t u y p q)=psi (σ ∘ y) (p.map σ)*psi (σ ∘ y) (q.map σ) := by
  rw [combine,map_add,map_mul,map_mul,h,zero_mul,add_zero,kill_t t u y σ h,kill_t t u y σ h]

end D7.Hub
