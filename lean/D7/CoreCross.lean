import D7.CoreEliminate

/-! # Nonnegative centre compensation and the two possible small shifts -/
noncomputable section
namespace D7.Seat
open Trunk Symbol Deck Pole

variable {j i : ℕ} {A B : Bag} {w : Laurent} {γ η : ℚ}

lemma Moment.double (m : Moment j A B) (n : A≠B) (x : Linear w)
    (e : w*responseAt A B 1+γ • responseAt A B 2=0) :
    γ=0 ∧ w=0 := two_shifts m.left m.right m.pos n x e

lemma Moment.compensate (m : Moment j A B) (n : A≠B) (hi : 0 < i) (x : Linear w)
    (pos : 0≤η) (e : w*responseAt A B 1+γ • responseAt A B 2=
      η • (y 1*b i*(responseAt A B (i+1)-z i*responseAt A B i))) :
    0≤γ ∧ atOne w+γ=0 := by
  by_cases z0 : η=0
  · rw [z0,zero_smul] at e
    obtain ⟨rfl,rfl⟩ := m.double n x e
    simp
  by_cases one : i=1
  · subst i
    rw [yb,one_mul,smul_sub] at e
    have a : (w+η • z 1)*responseAt A B 1+(γ-η) • responseAt A B 2=0 := by
      rw [add_mul,smul_mul_assoc,sub_smul]
      linear_combination e
    obtain ⟨t,q⟩ := m.double n (x.add ((linear_z 1).scale η)) a
    have r := congrArg atOne q
    rw [map_add,map_rat_smul,at_z,smul_eq_mul,mul_one,map_zero] at r
    rw [sub_eq_zero.mp t]
    exact ⟨pos,r⟩
  exact (cross_shifts m.left m.right m.pos n (by omega : 2 ≤ i) z0 x e).elim

lemma Data.excludes {W : RowRec.Side} {u : Stats} (d : Data W u) (h : Positive W) (ne : W≠0)
    {p : ℕ} (hp : 0<p) (e : 0 ≤ (p:ℚ)*u.beta)
    (f : atOne ((p:Laurent)*u.linear)+(p:ℚ)*u.beta=0) : False := by
  have a : (0:ℚ)<u.A := Nat.cast_pos.mpr (d.a_pos h ne)
  have b : (0:ℚ)<u.P := Nat.cast_pos.mpr (d.p_pos h)
  have m : (0:ℚ)<p := Nat.cast_pos.mpr hp
  rw [at_nat,d.evaluate,Stats.beta] at f
  have r : (p:ℚ)*u.P*u.D=0 := by linear_combination -f
  have k := (mul_eq_zero.mp r).resolve_left (mul_pos m b).ne'
  rw [Stats.beta,k,zero_sub,mul_neg,mul_neg] at e
  exact (neg_neg_of_pos (mul_pos m (mul_pos a b))).not_ge e

end D7.Seat
