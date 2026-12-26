import D7.PoleLinear

/-! # Reading a linear multiplier against the leading shift -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {h j s d : ℕ} {n : ℤ} {w l : Laurent} {a c γ : ℚ}

lemma nonzero_y (i : ℕ) : y i≠0 := left_ne_zero_of_mul_eq_one (yb i)
lemma nonzero_b (i : ℕ) : b i≠0 := right_ne_zero_of_mul_eq_one (yb i)
lemma jump_prev (hh : 0<h) : jump (h-1) h=1 := by
  simpa only [Nat.sub_add_cancel hh] using jump_next (h-1)

lemma Packet.lt_proj (p : Packet j A B) (k : Peak A B h s) (hd : 0<d)
    (lo : n<lowest j s) : proj h n (out d A B)=0 := by
  rw [p.coefficient k hd lo.le,ite_eq_right lo.ne]

lemma Packet.at_proj (p : Packet j A B) (k : Peak A B h s) (hd : 0<d) :
    proj h (lowest j s) (out d A B)=y (h+d)*core h s j A B := by
  rw [p.coefficient k hd le_rfl,ite_eq_left rfl]

lemma Packet.out_ne (p : Packet j A B) (hd : 0<d) : out d A B≠0 := by
  obtain ⟨h,s,k⟩ := p.hit
  intro e
  have r := p.at_proj k hd
  rw [e,map_zero] at r
  exact mul_ne_zero (nonzero_y _) (p.nonzero k) r.symm

lemma Packet.remove (p : Packet j A B) (k : Peak A B h s)
    (f : Fixed h l) (e : w=a • z h+(l+c • z (h-1)))
    (q : proj h (lowest j s-1) (w*out 1 A B)=0) : w=l+c • z (h-1) := by
  rw [e,add_mul,add_mul,map_add,map_add,project_z,project_z,jump_at,
    jump_prev (p.positive k),f,sub_neg_eq_add,sub_add_cancel,
    p.at_proj k (by decide),p.lt_proj k (by decide) (by omega),
    p.lt_proj k (by decide) (by omega),mul_zero,mul_zero,smul_zero,add_zero,add_zero] at q
  have ha : a=0 := by
    by_contra v
    exact smul_ne_zero v (mul_ne_zero (z_ne _) (mul_ne_zero (nonzero_y _) (p.nonzero k))) q
  rw [e,ha,zero_smul,zero_add]

lemma Packet.regular (p : Packet j A B) (k : Peak A B h s)
    (f : Fixed h l) (e : w=l+c • z (h-1)) :
    proj h (lowest j s) (w*out 1 A B+γ • out 2 A B)=
      (l*y (h+1)+γ • y (h+2))*core h s j A B := by
  rw [e,add_mul,map_add,map_add,f,project_z,jump_prev (p.positive k),p.at_proj k (by decide),
    p.lt_proj k (by decide) (by omega),mul_zero,smul_zero,add_zero,
    map_rat_smul,p.at_proj k (by decide),
    add_mul,mul_assoc,smul_mul_assoc]

lemma Packet.pin (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (u : proj h (lowest j s-1) (w*out 1 A B)=0)
    (v : proj h (lowest j s) (w*out 1 A B+γ • out 2 A B)=0) :
    ∃ c : ℚ, w=(-γ) • z (h+1)+ c • z (h-1) := by
  obtain ⟨a,c,l,f,e⟩ := x h (p.positive k)
  have t := p.remove k f e u
  rw [p.regular k f t] at v
  have r := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v).resolve_right (p.nonzero k))
  have b := congrArg (· * Pole.b (h+1)) r
  rw [mul_assoc,yb,mul_one,neg_mul,smul_mul_assoc,←z_eq] at b
  exact ⟨c,by rw [t,b,neg_smul]⟩

end D7.Pole
