import D7.PoleLeading

/-! # Two shifted cumulants have no nontrivial linear relation -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h s r : ℕ} {w : Laurent} {γ : ℚ}

lemma Packet.simple (p : Packet j A B) (k : Peak A B h s) (x : Linear w)
    (e : w*out 1 A B+γ • out 2 A B=0) :
    ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1) := by
  apply p.pin k x
  · have u := congrArg (proj h (lowest j s-1)) e
    rw [map_add,map_rat_smul,p.lt_proj k (by decide) (by omega),smul_zero,add_zero,
      map_zero] at u
    exact u
  rw [e,map_zero]

lemma distinct_pins (g : γ≠0)
    (u : ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1))
    (v : ∃ c : ℚ, w=(-γ) • z (r+1)+c • z (r-1)) : r≤h := by
  by_contra! m
  obtain ⟨b,e⟩ := u
  obtain ⟨c,f⟩ := v
  have q := congrArg (proj (r+2) 1) (e.symm.trans f)
  simp only [map_add,map_rat_smul,project_single] at q
  rw [jump_far (h:=r+2) (i:=h+1) (by omega) (by omega),
    jump_far (h:=r+2) (i:=h-1) (by omega) (by omega),
    jump_far (h:=r+2) (i:=r-1) (by omega) (by omega),jump_next] at q
  simp only [zero_ne_one,ite_false,ite_true,smul_zero,add_zero] at q
  exact smul_ne_zero (neg_ne_zero.mpr g) (z_ne _) q.symm

lemma fixed_pinned {t : ℕ} (m : h+2<t)
    (u : ∃ c : ℚ, w=(-γ) • z (h+1)+c • z (h-1)) : Fixed t w := by
  obtain ⟨c,rfl⟩ := u
  exact ((fixed_z (i:=h+1) (by omega) (by omega)).scale _).add
    ((fixed_z (i:=h-1) (by omega) (by omega)).scale _)

theorem Packet.two (p : Packet j A B) (x : Linear w)
    (e : w*out 1 A B+γ • out 2 A B=0) : γ=0 ∧ w=0 := by
  suffices g : γ=0 by
    rw [g,zero_smul,add_zero] at e
    exact ⟨g,(mul_eq_zero.mp e).resolve_right (p.out_ne (by decide))⟩
  by_contra g
  obtain ⟨h,s,k⟩ := p.hit
  have u := p.simple k x e
  have hh : oneRoot A B h := by
    intro a ha
    obtain ⟨n,b⟩ := peak_of ha
    have v := p.simple b x e
    exact le_antisymm (distinct_pins g u v) (distinct_pins g v u)
  obtain ⟨N,m⟩ := has_highest p.nz
  have t := p.sum_pos m
  have q := congrArg (proj (h+N+2) 1) e
  rw [map_add,fixed_pinned (by omega) u,p.gone hh m (by decide) (by omega),
    mul_zero,zero_add,map_rat_smul,map_zero] at q
  exact smul_ne_zero g (p.highest_ne hh m (by decide)) q

end D7.Pole
