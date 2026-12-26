import D7.StateCoupled

/-!
# One parameter for both possible assignments

The mixed products agree as a pair of polynomials in the reversing
coordinate. Taking their orders at zero distinguishes the effective
degrees. Their first nonzero coefficients retain the individual
zero-child factors.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {x z a r : ℚ}

lemma reverse_dark_eval (s : Side) (hr : 0 < r) (k : ℚ) :
    r^dimCount s *
      ((zeroRows s).map (darkTerm x x r⁻¹ z (a*(r⁻¹-z)) k x)).prod =
    reversedDark x z a r (r*k) s := by
  have he : r*(a*(r⁻¹-z)) = a*(1-z*r) := by
    rw [mul_left_comm,mul_sub,mul_inv_cancel₀ hr.ne',mul_comm r z]
  rw [reversedDark,←he,←funext (dark_reverse x z r r⁻¹ _ (mul_inv_cancel₀ hr.ne') k),
    Multiset.prod_map_mul,product_powers,dim_sum]

lemma reverse_head_eval (s : Side) (hr : 0 < r) :
    r^(dimCount s + effective s) * headValue x r⁻¹ z (a*(r⁻¹-z)) s =
      reverseHead x z a r s := by
  have e := reverse_dark_eval (x:=x) (z:=z) (a:=a) s hr 1
  have f := reverse_dark_eval (x:=x) (z:=z) (a:=a) s hr r⁻¹
  rw [mul_one] at e
  rw [mul_inv_cancel₀ hr.ne'] at f
  rw [reverseHead,←e,←f,headValue,pow_add]
  have h : r^effective s * r⁻¹^effective s = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
  linear_combination x*z^Trunk.leaves s * r^dimCount s *
    ((zeroRows s).map (darkTerm x x r⁻¹ z (a*(r⁻¹-z)) r⁻¹ x)).prod * h

lemma reverse_pair (m : Coupled s t u w) (hx : 0 < x) (hz : 0 < z)
    (ha : (z-1)*a=1+x) (hr : 0 < r) :
    reverseHead x z a r s * reverseHead x z a r t =
      reverseHead x z a r u * reverseHead x z a r w := by
  have he : r⁻¹*(1+x)+a*(r⁻¹-z)=z*(1+x+a*(r⁻¹-z)) := by
    linear_combination (z-r⁻¹)*ha
  have e := affected_head_identity m.compare m.lit m.es m.et m.ds m.dt
    x r⁻¹ z _ hx (inv_pos.mpr hr) hz he
  have ec : dimCount s + effective s + (dimCount t + effective t) =
      dimCount u + effective u + (dimCount w + effective w) := by
    have := m.exponents
    have := m.dims
    omega
  rw [←reverse_head_eval s hr,←reverse_head_eval t hr,←reverse_head_eval u hr,
    ←reverse_head_eval w hr,mul_mul_mul_comm,mul_mul_mul_comm (r^(dimCount u + effective u)),
    ←pow_add,←pow_add,ec,e]

lemma reverse_pair_poly (m : Coupled s t u w) (hx : 0 < x) (hz : 0 < z)
    (ha : (z-1)*a=1+x) :
    reverseHead (C x) (C z) (C a) X s * reverseHead (C x) (C z) (C a) X t =
    reverseHead (C x) (C z) (C a) X u * reverseHead (C x) (C z) (C a) X w := by
  have e (r : ℚ) (b : Side) :
      eval r (reverseHead (C x) (C z) (C a) X b) = reverseHead x z a r b := by
    unfold reverseHead reversedDark flippedDark terminalProd
    simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro r hr
  change eval r _ = eval r _
  rw [eval_mul,eval_mul,e,e,e,e]
  exact reverse_pair m hx hz ha hr

def initialMixed (x z a : ℚ) (s t : Side) :=
  z^Trunk.leaves s * darkFactors x z a (zeroRows s) * a^(zeroRows t).card

lemma initial_mixed (s t : Side) (x z a : ℚ) :
    ∃ P : Uni, mixed (C x) (C z) (C a) X s t = X^effective t * P ∧
      eval 0 P = initialMixed x z a s t := by
  refine ⟨_,rfl,?_⟩
  have e (b : Side) (k : Uni) :
      eval 0 (reversedDark (C x) (C z) (C a) X k b) =
      ((zeroRows b).map (flippedDark x z a 0 (eval 0 k))).prod := by
    unfold reversedDark flippedDark terminalProd
    simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]
  rw [eval_mul,eval_mul,eval_pow,eval_C,e,e,eval_one,eval_X,dark_selected_zero,initialMixed]
  have eq (c : Row) : flippedDark x z a 0 0 c = a := by
    simp [flippedDark,terminalProd,Multiset.map_const']
  rw [funext eq,Multiset.map_const',Multiset.prod_replicate]

lemma initial_pos (s t : Side) (hx : 0 < x) (hz : 0 < z) (ha : 0 < a) :
    0 < initialMixed x z a s t := by
  have e : 0 < darkFactors x z a (zeroRows s) := by
    apply rational_prod_pos
    intro c _
    have h : 0 < terminalProd x z c := rational_prod_pos _ _ (by intros; positivity)
    unfold darkMass
    positivity
  unfold initialMixed
  positivity

lemma initial_equal (hx : 0 < x) (hz : 0 < z) (ha : 0 < a)
    (h : mixed (C x) (C z) (C a) X s t = mixed (C x) (C z) (C a) X u w) :
    effective t=effective w ∧ initialMixed x z a s t = initialMixed x z a u w := by
  obtain ⟨p,e,hp⟩ := initial_mixed s t x z a
  obtain ⟨q,f,hq⟩ := initial_mixed u w x z a
  rw [e,f] at h
  have hn : eval 0 p ≠ 0 := by rw [hp]; exact (initial_pos s t hx hz ha).ne'
  have hm : eval 0 q ≠ 0 := by rw [hq]; exact (initial_pos u w hx hz ha).ne'
  have he := le_antisymm (exact_order hm h.symm) (exact_order hn h)
  rw [he] at h
  rw [←hp,←hq,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h]
  exact ⟨he,rfl⟩

end D7.State

