import D7.StatePeak

/-!
# Highest homogeneous comparison

No centre degree restriction is imposed. A second specialization
of this polynomial identity will separate the widths of the zero
children. The scalar b is kept until after specialization.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma top_level (m : Match s t u w) (h : bothLit s t) (b z v a : ℚ)
    (he : 1+v+a=z*(b+a)) : levelJoin 0 b z v a s t = levelJoin 0 b z v a u w := by
  let f := fun i j => levelJoin X (C b-X) (C z) (C v) (C a) i j
  have e (r : ℚ) (i j : Side) : eval r (f i j) = levelJoin r (b-r) z v a i j := by
    unfold f levelJoin levelL levelR shineL shineR shadeL shadeR terminalProd ground
    simp [eval_multiset_prod,Multiset.map_map,eval_mul,eval_pow]
  have k : f s t = f u w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [e,e]
    let x := (b-r)/r
    let g := a/r
    have hx : r*x=b-r := mul_div_cancel₀ _ hr.ne'
    have hg : r*g=a := mul_div_cancel₀ _ hr.ne'
    have hy : r*r⁻¹=1 := mul_inv_cancel₀ hr.ne'
    have ee : r⁻¹*(1+v)+g=z*(1+x+g) := by
      apply mul_left_cancel₀ hr.ne'
      linear_combination he + (1+v)*hy - z*hx + (1-z)*hg
    rw [←hx,←hg,←levelJoin_clear r z v x r⁻¹ g hy h,
      ←levelJoin_clear r z v x r⁻¹ g hy ((recognize m).mp h),exponent_total m,
      m.core _ _ _ _ _ ee]
  simpa only [e,sub_zero] using congrArg (eval 0) k

variable {K : Type} [CommRing K] (b z v a : K)

def roof (s t : Side) :=
    levelL 0 b z v a s * levelR 0 b z v a t +
    levelR 0 b z v a s * levelL 0 b z v a t +
    v*levelR 0 b z v a s*levelR 0 b z v a t

lemma level_ground (s t : Side) : levelJoin 0 b z v a s t = b*roof b z v a s t := by
  simp only [levelJoin,roof,zero_mul,zero_add]

lemma ground_zero (c : Row) : ground 0 b z c = b^c.card*z^c.sum := by
  induction c using Multiset.induction_on with
  | empty => simp [ground]
  | cons i c ih =>
    rw [ground,Multiset.map_cons,Multiset.prod_cons,←ground,ih,Multiset.card_cons,
      Multiset.sum_cons,pow_add,pow_succ,zero_add]
    ring

theorem roof_poly (m : Match s t u w) (h : bothLit s t) (b z v a : Uni)
    (hb : b ≠ 0) (he : 1+v+a=z*(b+a)) :
    roof b z v a s t = roof b z v a u w := by
  apply mul_left_cancel₀ hb
  rw [←level_ground,←level_ground]
  apply Polynomial.funext
  intro r
  have e := congrArg (eval r) he
  simp only [eval_add,eval_one,eval_mul] at e
  have g (i j : Side) : eval r (levelJoin 0 b z v a i j) =
      levelJoin 0 (eval r b) (eval r z) (eval r v) (eval r a) i j := by
    unfold levelJoin levelL levelR shineL shineR shadeL shadeR terminalProd ground
    simp [eval_multiset_prod,Multiset.map_map,eval_mul,eval_pow]
  rw [g,g,top_level m h _ _ _ _ e]

end D7.State
