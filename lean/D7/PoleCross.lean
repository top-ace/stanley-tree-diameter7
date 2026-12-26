import D7.PoleMiddle

/-! # Exclusion of the extra centre shift by separate variable projections -/
noncomputable section
namespace D7.Pole
open Trunk Deck Symbol

variable {A B : Bag} {j h i s : ℕ} {w : Laurent} {γ η : ℚ}

lemma proj_y_self (t : ℕ) : proj t 1 (y t)=y t := by simp [y,proj_unit,basis]

lemma proj_y_far {t r : ℕ} (m : t≠r) : proj t 0 (y r)=y r := by simp [y,proj_unit,basis,m]

lemma impossible_middle (hi : 2 ≤ i) (hh : 2≤h) (he : η≠0) (x : Linear w)
    (q : w*y (h+1)+γ • y (h+2)=η • (y 1*b i*(y (h+i+1)-kept h i*y (h+i)))) :
    False := by
  have t := congrArg (proj (h+i+1) 1) q
  obtain ⟨c,r⟩ := x.unit_part (h:=h+i+1) (by omega)
  rw [map_add,mul_comm w,fixed_y (by omega),r,Nat.add_sub_cancel,map_rat_smul,
    (fixed_y (by omega)).proj_eq one_ne_zero,smul_zero,add_zero,map_rat_smul,
    (fixed_y (by omega)).mul (fixed_b (by omega)),map_sub,proj_y_self,
    ((fix_kept (by omega) (by omega)).mul (fixed_y (by omega))).proj_eq one_ne_zero,
    sub_zero] at t
  have u := congrArg (proj (h+i) 0) t
  rw [fixed_y (by omega),map_rat_smul,project_single,jump_at,ite_eq_right (by decide),
    smul_zero,mul_zero,map_rat_smul,(fixed_y (by omega)).mul (fixed_b (by omega)),
    proj_y_far (by omega)] at u
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (nonzero_y _)) u.symm

theorem Packet.cross (p : Packet j A B) (hi : 2 ≤ i) (he : η≠0) (x : Linear w)
    (e : Cross A B w γ η i) : False := by
  have hh : oneRoot A B 1 := by
    intro a ha
    obtain ⟨s,k⟩ := peak_of ha
    by_contra z
    have m := p.positive k
    by_cases n : a.1=i
    · subst i
      exact p.not_centre k hi he x e
    obtain ⟨l,y,t⟩ := p.middle k hi (by omega) n x e
    exact impossible_middle hi (by omega) he y t
  obtain ⟨h,s,k⟩ := p.hit
  obtain ⟨a,ha,eq,_⟩ := k.hit
  rw [hh _ ha] at eq
  subst h
  obtain ⟨N,m⟩ := has_highest p.nz
  have t := p.sum_pos m
  have q := congrArg (proj (1+N+(i+1)) 1) e
  rw [map_add,fixed_pinned (by omega) (p.one_pin k hi x e),
    p.gone hh m (by decide) (by omega),mul_zero,zero_add,map_rat_smul,
    p.gone hh m (by decide) (by omega),smul_zero,map_rat_smul,
    (fixed_y (by omega)).mul (fixed_b (by omega)),map_sub,
    fixed_z (by omega) (by omega),p.gone hh m (d:=i) (by omega) (by omega),
    mul_zero,sub_zero] at q
  exact smul_ne_zero he (mul_ne_zero (mul_ne_zero (nonzero_y _) (nonzero_b _))
    (p.highest_ne hh m (by omega))) q.symm

theorem cross_shifts (u : Layer j A) (v : Layer j B) (hj : 0<j) (ne : A≠B)
    (hi : 2 ≤ i) (he : η≠0) (x : Linear w)
    (e : w*FD.delta A B (R 1)+γ • FD.delta A B (R 2)=
      η • (y 1*b i*(FD.delta A B (R (i+1))-z i*FD.delta A B (R i)))) : False := by
  have lay : Layer j (A+B) := fun a ha => (Multiset.mem_add.mp ha).elim (u a) (v a)
  obtain ⟨U,V,p,q⟩ := reduce_packet lay hj ne
  apply p.cross (γ:=γ) hi he x
  simp only [Cross,←q,out_delta u v]
  rw [mul_left_comm w,←mul_smul_comm,←mul_add,e,mul_left_comm (z i),←mul_sub,
    mul_left_comm (y 1*b i),mul_smul_comm]

end D7.Pole
