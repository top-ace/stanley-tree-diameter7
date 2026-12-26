import D7.StateCancel

/-!
# Vertex and edge weights in the three-state formula

The normalized invariant uses the polynomial transfer. On the locus
where the edge factors have no poles we identify it with the explicit
sum over states on the surviving core.
-/

noncomputable section
namespace D7.State
open D7.Cuts D7.Edges

variable {K : Type} [Field K] (x v y z g : K)

def bond (x v y g : K) : Fin 3 → Fin 3 → K :=
  ![![1,1,1], ![1,v/x,1/y], ![1,1/y,-(y+x)/(y*g)]]

/-- The factor at a vertex of type (d,h). The last coordinate
vanishes when h is positive. -/
def site (x y z g : K) (p : ℕ × ℕ) : Vector3 K :=
  ![1, x * y^p.1 * z^p.2, g * y^p.1 * (0:K)^p.2]

def retained {n : ℕ} (s : Multiset (Shape n)) :=
  s.filter fun b => arity n b ≠ 0

def conditioned : (n : ℕ) → Shape n → Vector3 K
  | 0, _ => fun _ => 1
  | n+1, b =>
    let s : Multiset (Shape n) := b
    fun i => ∑ j, bond x v y g i j * (site x y z g (label s) j *
      ((retained s).map fun c => conditioned n c j).prod)

def rootWeight {n : ℕ} (s : Multiset (Shape n)) (i : Fin 3) :=
  site x y z g (label s) i * ((retained s).map fun c => conditioned x v y z g n c i).prod

def incidence (y : K) : Vector3 K := ![1,y,y]
def base (x g : K) : Vector3 K := ![1,x,g]

lemma transfer_bonds (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (w : Vector3 K) (i : Fin 3) :
    transfer x v y g w i =
      incidence y i * ∑ j, bond x v y g i j * (base x g j * w j) := by
  rcases states i with rfl|rfl|rfl <;>
    simp [transfer,incidence,bond,base,Fin.sum_univ_three] <;> field_simp
  ring

lemma vertex_incidence (i : Fin 3) : vertex x y g i * incidence y i = y * base x g i := by
  rcases states i with rfl|rfl|rfl <;> simp [vertex,incidence,base,mul_comm]

lemma site_split (p : ℕ × ℕ) (i : Fin 3) :
    site x y z g p i = base x g i * (incidence y i ^ p.1 * tip z i ^ p.2) := by
  rcases states i with rfl|rfl|rfl <;> simp [site,base,incidence,tip,mul_assoc]

def compatible (n : ℕ) (b : Shape n) (i : Fin 3) : Prop :=
  message x v y z g n b i =
    if arity n b = 0 then tip z i else incidence y i * conditioned x v y z g n b i

lemma side_split {n : ℕ} (ih : ∀ b : Shape n, ∀ i, compatible x v y z g n b i)
    (s : Multiset (Shape n)) (i : Fin 3) :
    side x v y z g s i =
      (incidence y i ^ (label s).1 * tip z i ^ (label s).2) *
      ((retained s).map fun b => conditioned x v y z g n b i).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [side,retained,label]
  | cons b s h =>
    have hi := ih b i
    unfold compatible at hi
    by_cases hb : arity n b = 0 <;>
      simp [side,retained,label,hb,hi,pow_succ] at h ⊢ <;> rw [h] <;> ring

lemma root_step {n : ℕ} (ih : ∀ b : Shape n, ∀ i, compatible x v y z g n b i)
    (s : Multiset (Shape n)) (i : Fin 3) :
    rootWeight x v y z g s i = base x g i * side x v y z g s i := by
  rw [rootWeight,site_split,side_split x v y z g ih,mul_assoc]

lemma compatible_all (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    (n : ℕ) (b : Shape n) (i : Fin 3) : compatible x v y z g n b i := by
  induction n generalizing i with
  | zero => simp [compatible,arity,message]
  | succ n ih =>
    change Multiset (Shape n) at b
    by_cases h : b.card = 0
    · simp [compatible,arity,message,h]
    simp only [compatible,arity,message,h,ite_false]
    change transfer x v y g (side x v y z g b) i =
      incidence y i * ∑ j, bond x v y g i j * rootWeight x v y z g b j
    rw [transfer_bonds _ _ _ _ hx hy hg]
    simp only [root_step x v y z g ih]

def core {n : ℕ} (s t : Multiset (Shape n)) : K :=
  scaledCore x v y z g s t / y

theorem core_expansion (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0)
    {n : ℕ} (s t : Multiset (Shape n)) :
    core x v y z g s t =
      ∑ i, rootWeight x v y z g s i *
        ∑ j, bond x v y g i j * rootWeight x v y z g t j := by
  rw [core,div_eq_iff hy,scaledCore,joined,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h := compatible_all x v y z g hx hy hg n
  rw [transfer_bonds _ _ _ _ hx hy hg]
  simp only [root_step x v y z g h]
  rw [mul_left_comm (side x v y z g s i),←mul_assoc,vertex_incidence]
  ring

theorem core_eq {n : ℕ} {s t u w : Multiset (Shape n)}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : cutTable s t = cutTable u w) (x v y z g : K)
    (he : y * (1+v) + g = z * (1+x+g)) :
    core x v y z g s t = core x v y z g u w := by
  rw [core,core,scaledCore_eq hs ht hu hw h x v y z g he]

end D7.State

