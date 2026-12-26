import D7.RowRecShape
import D7.ThreeSizes

/-!
# The three-size profile

Two moments determine the diagonal coefficients up to scale. The off-
diagonal terms of the product identity supply precisely the three columns
of the existing coefficient test.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {x y z : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.triple_sum (e : Obstruction L 2 2 f g c T)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    T = C (f x*g y+f y*g x)*lin z^2 + C (f x*g z+f z*g x)*lin y^2 +
      C (f y*g z+f z*g y)*lin x^2 := by
  have hW := triple_column (L:=L+L) (k:=2+2) hxy hxz hyz
    (by rw [Multiset.toFinset_add,Finset.union_idempotent,hs])
    (by rw [Multiset.count_add,hx]) (by rw [Multiset.count_add,hy])
    (by rw [Multiset.count_add,hz]) c
  apply mul_left_cancel₀ (base_monic L).ne_zero
  rw [e.total,hW,triple_column hxy hxz hyz hs hx hy hz f,
    triple_column hxy hxz hyz hs hx hy hz g,triple_base hxy hxz hyz hs hx hy hz,
    eq_neg_of_add_eq_zero_left (e.cancel (p:=x) (by omega)),
    eq_neg_of_add_eq_zero_left (e.cancel (p:=y) (by omega)),
    eq_neg_of_add_eq_zero_left (e.cancel (p:=z) (by omega))]
  simp only [map_neg,map_mul,map_add]
  ring

lemma Obstruction.diagonal_values (e : Obstruction L 2 2 f g c T)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (ha : active L c={x,y,z}) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) :
    ∃ d : ℚ, d≠0 ∧ f x*g x=d*((y:ℚ)-z) ∧ f y*g y=d*((z:ℚ)-x) ∧
      f z*g z=d*((x:ℚ)-y) := by
  have hn : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  have card := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [hs,Finset.sum_insert hn,Finset.sum_pair hyz,hx,hy,hz] at card
  have e₀ := e.moments 0 (by omega)
  have e₁ := e.moments 1 (by omega)
  simp only [atInfinity,hs,Finset.sum_insert hn,Finset.sum_pair hyz,pow_zero,one_mul,pow_one]
    at e₀ e₁
  have dx := e.cancel (p:=x) (by omega)
  have dy := e.cancel (p:=y) (by omega)
  have dz := e.cancel (p:=z) (by omega)
  have ne := (active_mem.mp (show x ∈ active L c by rw [ha]; simp)).2
  have h : (y:ℚ)-z≠0 := sub_ne_zero.mpr (Nat.cast_injective.ne hyz)
  refine ⟨-c x/((y:ℚ)-z),div_ne_zero (neg_ne_zero.mpr ne) h,?_,?_,?_⟩
  · rw [div_mul_cancel₀ _ h]
    linear_combination dx
  · field_simp
    linear_combination ((y:ℚ)-z)*dy-e₁+(z:ℚ)*e₀
  · field_simp
    linear_combination ((y:ℚ)-z)*dz+e₁-(y:ℚ)*e₀

lemma row_div (x y : ℕ) : (lin x^2 * lin y^2).divX = Triples.row x y := by
  apply mul_left_cancel₀ (show (X : Poly)≠0 from X_ne_zero)
  rw [mul_comm X,undiv,Triples.row_identity,lin,lin,eval_mul,eval_pow,eval_pow,eval_add,eval_add,
    eval_X,zero_add,zero_add,eval_C,eval_C,←mul_pow (x:ℚ) (y:ℚ),map_pow]
  rfl

lemma square_div (x : ℕ) : (lin x^2).divX = Low.lin (2*x) := by
  apply mul_right_cancel₀ (show (X : Poly)≠0 from X_ne_zero)
  rw [undiv]
  simp [lin,Low.lin,eval_pow,map_ofNat]
  ring

lemma triple_div (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) (hs : L.toFinset={x,y,z})
    (hx : L.count x=2) (hy : L.count y=2) (hz : L.count z=2) (f : ℕ → ℚ) :
    (column L 2 f).divX = C (f x)*Triples.row y z + C (f y)*Triples.row x z +
      C (f z)*Triples.row x y := by
  rw [triple_column hxy hxz hyz hs hx hy hz f,divX_add,divX_add,divX_C_mul,divX_C_mul,
    divX_C_mul,row_div,row_div,row_div]

lemma triple_relation (x y z e₁ e₂ e₃ f₁ f₂ f₃ d : ℚ) (B : Poly)
    (h₁ : e₁*f₁=d*(y-z)) (h₂ : e₂*f₂=d*(z-x)) (h₃ : e₃*f₃=d*(x-y))
    (cross : B * (C (e₁*f₂+e₂*f₁)*Low.lin (2*z) + C (e₁*f₃+e₃*f₁)*Low.lin (2*y) +
        C (e₂*f₃+e₃*f₂)*Low.lin (2*x)) =
      (C e₁*Triples.row y z + C e₂*Triples.row x z + C e₃*Triples.row x y) *
      (C f₁*Triples.row y z + C f₂*Triples.row x z + C f₃*Triples.row x y)) :
    C (e₁*f₂+e₂*f₁)*(Triples.row y z * Triples.row x z - B * Low.lin (2*z)) +
    C (e₁*f₃+e₃*f₁)*(Triples.row y z * Triples.row x y - B * Low.lin (2*y)) +
    C (e₂*f₃+e₃*f₂)*(Triples.row x z * Triples.row x y - B * Low.lin (2*x)) +
    C d * Triples.last x y z = 0 := by
  have a := congrArg (C : ℚ →+* Poly) h₁
  have b := congrArg (C : ℚ →+* Poly) h₂
  have c := congrArg (C : ℚ →+* Poly) h₃
  simp only [Triples.last,map_add,map_mul] at a b c cross ⊢
  linear_combination -cross - Triples.row y z^2*a - Triples.row x z^2*b - Triples.row x y^2*c

theorem Obstruction.not_triple (e : Obstruction L 2 2 f g c T) :
    ¬TripleShape L 2 2 c := by
  rintro ⟨x,y,z,hxy,hxz,hyz,ha,hs,hx,hy,hz,_,_⟩
  obtain ⟨d,hd,dx,dy,dz⟩ := e.diagonal_values hxy hxz hyz ha hs hx hy hz
  have exp := e.cross
  rw [e.triple_sum hxy hxz hyz hs hx hy hz,divX_add,divX_add,divX_C_mul,divX_C_mul,
    divX_C_mul,square_div,square_div,square_div,triple_div hxy hxz hyz hs hx hy hz,
    triple_div hxy hxz hyz hs hx hy hz] at exp
  have hb : X*(base L).divX=Low.lin x^2*Low.lin y^2*Low.lin z^2-C ((x:ℚ)*y*z)^2 := by
    rw [mul_comm,undiv,triple_base hxy hxz hyz hs hx hy hz]
    simp [lin,Low.lin,eval_mul,eval_pow,mul_pow]
  have pos (p : ℕ) (h : p ∈ L.toFinset) : 0<(p:ℚ) :=
    Nat.cast_pos.mpr (e.positive p (Multiset.mem_toFinset.mp h))
  exact Triples.no_relation (pos x (by rw [hs]; simp)) (pos y (by rw [hs]; simp))
    (pos z (by rw [hs]; simp)) (Nat.cast_injective.ne hxy) (Nat.cast_injective.ne hyz)
    (Nat.cast_injective.ne hxz.symm) _ hb _ _ _ d hd
    (triple_relation _ _ _ _ _ _ _ _ _ _ _ dx dy dz exp)

end D7.RowRec
