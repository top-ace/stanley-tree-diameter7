import D7.PoleExtra

/-! # Reading the coefficient at a root other than the centre label -/
noncomputable section
namespace D7.Pole
open Trunk Deck

variable {A B : Bag} {j h i s : ℕ} {w : Laurent} {γ η : ℚ} {n : ℤ}

def kept (h i : ℕ) := if h=i+1 then (0:Laurent) else z i

lemma fix_kept {t : ℕ} (p : t≠i) (q : t≠i+1) : Fixed t (kept h i) := by
  unfold kept
  split
  · exact Fixed.zero _
  exact fixed_z p q

lemma Packet.second_proj (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (ne : h≠i) (lo : n≤lowest j s) :
    proj h n (out (i+1) A B-z i*out i A B)=
      if n=lowest j s then (y (h+i+1)-kept h i*y (h+i))*core h s j A B else 0 := by
  rw [map_sub,p.coefficient k (by omega) lo,←Nat.add_assoc,kept]
  by_cases t : h=i+1
  · have g : jump i h=1 := by rw [t,jump_next]
    rw [ite_eq_left t,z,proj_shift,g,p.lt_proj k (by omega) (by omega)]
    simp
  rw [ite_eq_right t,fixed_z ne t,p.coefficient k (by omega) lo]
  split <;> simp [sub_mul,mul_assoc]

lemma Packet.right_low (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (ne : h≠i) (e : Cross A B w γ η i) :
    proj h (lowest j s-1) (w*out 1 A B)=0 := by
  have q := congrArg (proj h (lowest j s-1)) e
  rw [map_add,map_rat_smul,p.lt_proj k (by decide) (by omega),smul_zero,add_zero,
    map_rat_smul,mul_assoc (y 1),y,proj_shift,fixed_b ne,p.second_proj k hi ne
      (by simp only [basis];split <;> omega),ite_eq_right (by
        simp only [basis];split <;> omega),mul_zero,mul_zero,smul_zero] at q
  exact q

lemma Packet.one_pin (p : Packet j A B) (k : Peak A B 1 s)
    (hi : 2 ≤ i) (x : Linear w) (e : Cross A B w γ η i) :
    ∃ c : ℚ, w=(-γ) • z (1+1)+c • z (1-1) := by
  apply p.pin k x (p.right_low k hi (by omega) e)
  rw [show w*out 1 A B+γ • out 2 A B=_ from e,
    map_rat_smul,mul_assoc (y 1),y,proj_shift,fixed_b (by omega),
    p.second_proj k hi (by omega) (by simp [basis]),
    ite_eq_right (by simp [basis]),mul_zero,mul_zero,smul_zero]

lemma Packet.middle (p : Packet j A B) (k : Peak A B h s)
    (hi : 2 ≤ i) (hh : 2≤h) (ne : h≠i) (x : Linear w) (e : Cross A B w γ η i) :
    ∃ l, Linear l ∧ l*y (h+1)+γ • y (h+2)=
      η • (y 1*b i*(y (h+i+1)-kept h i*y (h+i))) := by
  obtain ⟨a,c,l,f,r⟩ := x h (by omega)
  have q := p.remove k f r (p.right_low k hi ne e)
  have xl : Linear l := by
    rw [q] at x
    simpa using x.sub ((linear_z (h-1)).scale c)
  refine ⟨l,xl,?_⟩
  have u := congrArg (proj h (lowest j s)) e
  rw [p.regular k f q,map_rat_smul,(fixed_y (by omega)).mul (fixed_b ne),
    p.second_proj k hi ne le_rfl,ite_eq_left rfl,←mul_assoc,←smul_mul_assoc] at u
  exact mul_right_cancel₀ (p.nonzero k) u

end D7.Pole
