import D7.PoleReduce

/-! # The pole at the specified centre label in the four-term relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h i s d : ℕ} {w : Laurent} {γ η : ℚ} {n : ℤ}

def Cross (A B : Bag) (w : Laurent) (γ η : ℚ) (i : ℕ) :=
  w*out 1 A B+γ • out 2 A B=
    η • (y 1*b i*(out (i+1) A B-z i*out i A B))

lemma fixed_y (m : h≠i) : Fixed h (y i) := fixed_unit (by simp [basis,m])
lemma fixed_b (m : h≠i) : Fixed h (b i) := fixed_unit (by simp [basis,m])
lemma Fixed.mul {l r : Laurent} (u : Fixed h l) (v : Fixed h r) : Fixed h (l*r) := by
  intro n a
  rw [mul_assoc,u,v,mul_assoc]

lemma Fixed.proj_eq {l : Laurent} (u : Fixed h l) (m : n≠0) : proj h n l=0 := by
  have t := u n 1
  have e : proj h n 1=0 := by
    rw [←unit_zero,proj_unit,Pi.zero_apply,ite_eq_right m.symm]
  rwa [e,mul_one,mul_zero] at t

lemma Linear.unit_part (x : Linear w) (m : 0<h) : ∃ c : ℚ, proj h 1 w=c • z (h-1) := by
  obtain ⟨a,c,l,f,rfl⟩ := x h m
  refine ⟨c,?_⟩
  rw [map_add,map_add,map_rat_smul,map_rat_smul,f.proj_eq one_ne_zero,
    project_single,project_single,jump_at,jump_prev m,ite_eq_left rfl,
    ite_eq_right (by decide),smul_zero,zero_add,zero_add]

lemma Packet.lower (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (lo : n<lowest j s-1) : proj h n (w*out 1 A B+γ • out 2 A B)=0 := by
  obtain ⟨a,c,l,f,rfl⟩ := x h (p.positive k)
  rw [add_mul,add_mul,map_add,map_add,map_add,project_z,project_z,jump_at,
    jump_prev (p.positive k),f,map_rat_smul]
  repeat' rw [p.lt_proj k (by decide) (by omega)]
  simp

lemma cross_at (hi : 2 ≤ i) (T : Laurent) (n : ℤ) :
    proj i n (y 1*b i*T)=y 1*b i*proj i (n+1) T := by
  rw [mul_assoc,fixed_y (by omega),b,proj_shift,Pi.neg_apply,
    show basis i i=1 by simp [basis],sub_neg_eq_add,mul_assoc]

lemma Packet.not_centre (p : Packet j A B) (k : Peak A B i s)
    (hi : 2 ≤ i) (he : η≠0) (x : Linear w) (e : Cross A B w γ η i) : False := by
  have t := congrArg (proj i (lowest j s-2)) e
  rw [p.lower k x (by omega),map_rat_smul,cross_at hi,map_sub,
    p.lt_proj k (by omega) (by omega),z,proj_shift,jump_at,
    show lowest j s-2+1 - -1=lowest j s by omega,p.at_proj k (by omega),
    zero_sub] at t
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (neg_ne_zero.mpr (mul_ne_zero (z_ne _) (mul_ne_zero (nonzero_y _) (p.nonzero k))))) t.symm

end D7.Pole
