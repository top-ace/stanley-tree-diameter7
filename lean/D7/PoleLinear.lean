import D7.PoleLast

/-! # Linear forms in consecutive ratios, split at one root -/
noncomputable section
namespace D7.Pole
open Trunk

def jump (i : ℕ) := basis (i+1) - basis i
def z (i : ℕ) := unit (jump i)
def Fixed (h : ℕ) (w : Laurent) :=
  ∀ n a, proj h n (w*a)=w*proj h n a

def Linear (w : Laurent) := ∀ h, 0<h →
  ∃ (a c : ℚ) (l : Laurent), Fixed h l ∧ w=a • z h+(l+c • z (h-1))

lemma jump_at (h : ℕ) : jump h h = -1 := by simp [jump,basis]
lemma jump_next (h : ℕ) : jump h (h+1) = 1 := by simp [jump,basis]
lemma jump_far {h i : ℕ} (a : h≠i) (b : h≠i+1) : jump i h=0 := by simp [jump,basis,a,b]

lemma z_eq (i : ℕ) : z i=y (i+1)*b i := by rw [z,jump,sub_eq_add_neg,y,b,plus]
lemma z_ne (i : ℕ) : z i≠0 := by
  rw [z_eq]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (yb _)) (right_ne_zero_of_mul_eq_one (yb i))

lemma Fixed.zero (h : ℕ) : Fixed h 0 := by intro n a; simp
lemma Fixed.one (h : ℕ) : Fixed h 1 := by intro n a; simp

variable {w u : Laurent} {h i : ℕ}

lemma Fixed.add (x : Fixed h w) (y : Fixed h u) : Fixed h (w+u) := by
  intro n a
  rw [add_mul,map_add,x,y,add_mul]

lemma Fixed.scale (x : Fixed h w) (q : ℚ) : Fixed h (q • w) := by
  intro n a
  rw [smul_mul_assoc,map_rat_smul,x,smul_mul_assoc]

lemma fixed_unit {e : Vector} (t : e h=0) : Fixed h (unit e) := by
  intro n a
  rw [proj_shift,t,sub_zero]

lemma fixed_z (p : h≠i) (q : h≠i+1) : Fixed h (z i) := fixed_unit (jump_far p q)

lemma Linear.zero : Linear 0 := by
  intro h _
  exact ⟨0,0,0,Fixed.zero h,by simp⟩

lemma linear_z (i : ℕ) : Linear (z i) := by
  intro h _
  by_cases e : h=i
  · exact ⟨1,0,0,Fixed.zero h,by simp [e]⟩
  by_cases f : h=i+1
  · exact ⟨0,1,0,Fixed.zero h,by simp [f]⟩
  exact ⟨0,0,z i,fixed_z e f,by simp⟩

lemma Linear.add (x : Linear w) (y : Linear u) : Linear (w+u) := by
  intro h p
  obtain ⟨a,c,l,e,rfl⟩ := x h p
  obtain ⟨b,d,m,f,rfl⟩ := y h p
  exact ⟨a+b,c+d,l+m,e.add f,by rw [add_smul,add_smul];abel⟩

lemma Linear.scale (x : Linear w) (q : ℚ) : Linear (q • w) := by
  intro h p
  obtain ⟨a,c,l,e,rfl⟩ := x h p
  exact ⟨q*a,q*c,q • l,e.scale q,by simp only [smul_add,mul_smul]⟩

lemma Linear.sub (x : Linear w) (y : Linear u) : Linear (w-u) := by
  simpa [sub_eq_add_neg] using x.add (y.scale (-1))

lemma proj_tail (r : ℚ) (p : Laurent) (n : ℤ) (v : Vector) :
    proj h n (r • unit v*p)=r • (unit v*proj h (n-v h) p) := by
  rw [smul_mul_assoc,map_rat_smul,proj_shift]

lemma project_z (r : ℚ) (p : Laurent) (n : ℤ) :
    proj h n (r • z i*p)=r • (z i*proj h (n-jump i h) p) := proj_tail _ _ _ _

lemma project_single (h : ℕ) (n : ℤ) (i : ℕ) :
    proj h n (z i)=if jump i h=n then z i else 0 := proj_unit _ _ _

end D7.Pole
