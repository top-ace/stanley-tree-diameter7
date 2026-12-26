import D7.Simultaneous

/-!
# A line transverse to U inside V = 0

Only the two free coordinates of the candidate are varied. The
point at parameter zero is the simultaneous witness. Moments zero
and one are fixed to 1 and 0 throughout.
-/

noncomputable section
open Polynomial
namespace D7.Moments
open Ratio Low

def Uline (p : Row) (s : ℚ) (Z : ℕ → Poly) :=
  ∑ i ∈ Finset.range (p.card-1), C (B p s i) * Z (p.card-i)

def Vline (p : Row) (s : ℚ) (Z : ℕ → Poly) :=
  ∑ i ∈ Finset.range p.card, C (B p s i) * Z (p.card+1-i)

def slope (p : Row) (s : ℚ) (i : ℕ) :=
  if i=p.card then (B p s 0)⁻¹
  else if i=p.card+1 then -(B p s 1)/(B p s 0)^2 else 0

def line (p : Row) (s : ℚ) (M : ℕ → ℚ) (i : ℕ) : Poly :=
  if i=0 then 1 else if i=1 then 0 else C (M i) + C (slope p s i)*X

variable (p q : Row) (s : ℚ) (M : ℕ → ℚ)

lemma along {i : ℕ} (hi : 2 ≤ i) : line q s M i = C (M i) + C (slope q s i)*X := by
  simp [line,show i≠0 by omega,show i≠1 by omega]

lemma at_origin {i : ℕ} (hi : 2 ≤ i) : eval 0 (line q s M i) = M i := by
  rw [along q s M hi]
  simp

lemma on_U :
    Uline p s (line q s M) = C (U p s M) + C (U p s (slope q s)) * X := by
  rw [Uline,U,U,map_sum,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [along q s M (show 2≤p.card-i by omega),map_mul,map_mul,mul_add,mul_assoc]

lemma on_V :
    Vline p s (line q s M) = C (V p s M) + C (V p s (slope q s)) * X := by
  rw [Vline,V,V,map_sum,map_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [along q s M (show 2≤p.card+1-i by omega),map_mul,map_mul,mul_add,mul_assoc]

lemma origin_U : eval 0 (Uline p s (line q s M)) = U p s M := by rw [on_U]; simp
lemma origin_V : eval 0 (Vline p s (line q s M)) = V p s M := by rw [on_V]; simp

lemma slope_U (hq : 3≤q.card) (hn : eval s (poly q)≠0) : U q s (slope q s)=1 := by
  rw [U,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_zero,slope,ite_eq_left rfl,zero,mul_inv_cancel₀ hn]
  intro i hi ne
  rw [Finset.mem_range] at hi
  rw [slope,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]

lemma slope_V (hq : 3≤q.card) (hn : eval s (poly q)≠0) : V q s (slope q s)=0 := by
  rw [V,←Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show 0<q.card by omega)),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_erase.mpr
      ⟨by decide,Finset.mem_range.mpr (by omega)⟩)]
  · rw [Nat.sub_zero,Nat.add_sub_cancel,slope,ite_eq_right (by omega),ite_eq_left rfl,
      slope,ite_eq_left rfl,zero]
    field_simp
    ring
  intro i hi hne
  obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
  rw [Finset.mem_range] at hi
  rw [slope,ite_eq_right (by omega),ite_eq_right (by omega),mul_zero]

theorem transverse (hq : 3≤q.card) (hn : eval s (poly q)≠0)
    (hu : U q s M=0) (hv : V q s M=0) :
    Uline q s (line q s M)=X ∧ Vline q s (line q s M)=0 := by
  rw [on_U,on_V,hu,hv,slope_U _ _ hq hn,slope_V _ _ hq hn]
  simp

end D7.Moments
