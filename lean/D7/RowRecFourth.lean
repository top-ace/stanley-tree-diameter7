import D7.RowRecNormalize

/-!
# No fourth-order change

Uniform profiles have already been excluded by the two radii. The
length-five case is a direct common-factor obstruction. In the only
remaining case the residual factor is a square of three linear forms.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

lemma scale_three_squares {p : ℕ} (hp : 0<p) (x y z : ℕ) :
    scale (p:ℚ) 6 (lin x^2*(lin y^2*lin z^2)) =
      (Low.lin ((x:ℚ)/p)*Low.lin ((y:ℚ)/p)*Low.lin ((z:ℚ)/p))^2 := by
  have ne : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [←mul_assoc,←mul_pow,←mul_pow,show 6=2*((1+1)+1) by rfl,scale_pow,scale_mul,
    scale_mul,scale_lin _ ne,scale_lin _ ne,scale_lin _ ne]

variable {A B W V : Side} {p : ℕ}

theorem Narrow.fourth_last (e : Narrow A B W V 4 p)
    (m : A.card=7) (a : (profile A).count p=6) (b : (profile B).count p=0)
    (g : mark (movingSide B V 4) p=0) (w : unused B V 4 p=0) (xs : copies B V 4 p=[6,6,6]) :
    False := by
  obtain ⟨t,ht,left⟩ := e.spare (m:=6) m a.ge
  have deg := e.unused_degree
  have total := copies_total B V 4 p
  rw [xs,g] at deg
  rw [xs,b,w] at total
  norm_num at deg total
  obtain ⟨x,y,z,hxy,hxz,hyz,hs,hx,hy,hz⟩ := copies_three (List.Perm.of_eq xs)
  have hu := (extra_factors e g).2
  rw [(larger_empty g (by omega)).1,mul_one,hs,
    Finset.prod_insert (by simp [hxy,hxz] : x ∉ ({y,z}:Finset ℕ)),Finset.prod_pair hyz,
    hx,hy,hz] at hu
  have forced := e.normalized (by omega) left (by decide) 18
  obtain ⟨c,_,eq⟩ := forced.2
  change scale (p:ℚ) 6 (unusedPolynomial B V 4) =
    (Low.lin 1^6*Low.lin ((t:ℚ)/p)).divX+C c*(Low.lin 1^2*Low.lin ((t:ℚ)/p)).divX at eq
  rw [hu,show 6-4=2 by rfl,scale_three_squares e.distinguished_pos,div_six,num_four] at eq
  exact Low.exclude_three_sixes _ _ _ _ _
    (div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr e.distinguished_pos)) eq

theorem Narrow.not_four (e : Narrow A B W V 4 p) : False := by
  rcases Profiles.fourth e.feasible (e.higher (Or.inr rfl)) with
    ⟨unif,_⟩|⟨m,_,hb,_,hs⟩|⟨m,a,b,g,_,w,xs⟩
  · exact e.not_uniform (Or.inr rfl) unif
  · have total := copies_total B V 4 p
    exact e.data.common_high e.order e.onLeft (by rw [group_card]; exact hb)
      (by omega) (by omega)
  · exact e.fourth_last m a b g w xs

theorem DifferentData.second_only (e : DifferentData A B W V) (data : Weak (A+B) (W+V)) :
    (G labels A=G labels W ∧ G labels B=G labels V) ∨ ∃ q, Narrow A B W V 2 q := by
  rcases e.cases with equal|⟨h,o⟩
  · exact Or.inl equal
  obtain ⟨q,en⟩ := e.narrow o data
  rcases en.range with rfl|rfl|rfl
  · exact Or.inr ⟨q,en⟩
  · exact False.elim en.not_three
  · exact False.elim en.not_four

end D7.RowRec
