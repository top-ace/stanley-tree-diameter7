import D7.StateSingularEqual

/-!
# The first surviving factor in the singular case

The two trees have equal cleared first coefficients at every
nondegenerate point. The centre on the active side has at least two
children, so its direct row is already determined by the branching
test. No assignment of zero rows is used.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

lemma Singular.count (m : Singular s t u w) : (positive t).card=(positive w).card := by
  simpa only [Multiset.card_map] using congrArg Multiset.card m.children

lemma Singular.bright (m : Singular s t u w) (k : positive t ≠ 0) : positive w ≠ 0 :=
  fun e => k (m.inverse.quiet e)

lemma Singular.active_direct (m : Singular s t u w) (k : positive t ≠ 0) :
    direct t = direct w := by
  have ht : 2 ≤ (Trunk.children t).card := by
    rw [zero_child_count,zero_widths]
    exact Nat.add_le_add (Multiset.card_pos.mpr m.dt) (Multiset.card_pos.mpr k)
  rcases branching_centres m.compare with ⟨_,e⟩|⟨_,e⟩
  · exact e.2 ht
  have h := (e.2 ht).trans (bare_parts m.eu).1
  have g := m.direct_size
  rw [h,Multiset.card_zero] at g
  exact h.trans (Multiset.card_eq_zero.mp g.symm).symm

lemma Singular.widths (m : Singular s t u w) :
    (unpadded t).map Multiset.card = (unpadded w).map Multiset.card := by
  have k := congrArg (Multiset.map Prod.fst) m.children
  simpa only [unpadded,Multiset.map_map,Function.comp_def,childType] using k

lemma Singular.weight (m : Singular s t u w) :
    lightCount t = lightCount w := by
  simpa only [unpadded,Multiset.map_map,Function.comp_def,lightCount]
    using congrArg Multiset.sum m.widths

lemma Singular.clear (m : Singular s t u w) {a b y : ℚ}
    (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    litScale a b y t * nextFactor a b y s t = litScale a b y w * nextFactor a b y u w := by
  have e := next_coefficient a b y m.lit.1 m.lit.2 m.es
  rw [deformation_eq a b y m.compare,lit_count_eq m.compare m.lit,
      next_coefficient a b y m.right_lit.1 m.right_lit.2 m.eu,sideScale,sideScale] at e
  apply mul_left_cancel₀ hy
  have g : darkScale a b y s * darkScale a b y t =
      darkScale a b y u * darkScale a b y w := by
    rw [darkScale_product,darkScale_product,packet_weights m.compare m.lit]
  have k (v : Side) : darkScale a b y v ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy'))
  apply mul_left_cancel₀ (mul_ne_zero (k u) (k w))
  calc
    _ = y*(darkScale a b y s*(litScale a b y t*darkScale a b y t)*nextFactor a b y s t) :=
      by rw [←g]; ring
    _ = _ := by rw [←e];ring

def reversedTerm (v : ℚ) (c : Row) : Uni :=
  (c.map fun i : ℕ => C v-X*C (i:ℚ)).prod

def nearProduct (a v : ℚ) (t : Side) : Uni :=
  ((unpadded t).map fun c => C (residue a c)-reversedTerm v c).prod

def nearNum (a v : ℚ) (s : Side) : Uni :=
  C ((v-a)*(a-resident s)) - (X-1)*C (singleLabels s:ℚ)

def farNum (a v : ℚ) (s : Side) : Uni :=
  C (v-a)*(C v-X*C (resident s)) - X*(X-1)*C (singleLabels s:ℚ)

def nearTest (a v : ℚ) (s t : Side) :=
  nearProduct a v t * (nearNum a v s*C (residue a (direct t)) -
    X^((positive t).card-1)*farNum a v s*reversedTerm v (direct t))

lemma reversed_eval (v : ℚ) {y : ℚ} (hy : y ≠ 0) (c : Row) :
    eval y (reversedTerm v c) = y^c.card*residue (v/y) c := by
  induction c using Multiset.induction_on with
  | empty => simp [reversedTerm,residue]
  | cons i c ih =>
    simp only [reversedTerm,residue,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,
      eval_X,eval_C,Multiset.card_cons,pow_succ] at *
    rw [ih]
    field_simp

lemma near_eval (a v : ℚ) {y : ℚ} (hy : y ≠ 0) (s t : Side) (k : positive t ≠ 0) :
    eval y (nearTest a v s t) = litScale a (v/y) y t*nextFactor a (v/y) y s t := by
  have e : eval y (nearProduct a v t) = litScale a (v/y) y t := by
    simp [nearProduct,unpadded,litScale,leadRow,Multiset.map_map,eval_multiset_prod,
      reversed_eval v hy]
  have f : eval y (nearNum a v s) = numerator a (v/y) y a s := by
    simp only [nearNum,numerator,correction,resident,eval_sub,eval_C,eval_mul,eval_X,eval_one]
    field_simp
    ring
  have g : eval y (farNum a v s) = y*numerator a (v/y) y (v/y) s := by
    simp only [farNum,numerator,correction,resident,eval_sub,eval_C,eval_mul,eval_X,eval_one]
    field_simp
    ring
  have p : y^effective t = y^((positive t).card-1)*y*y^(direct t).card := by
    rw [←pow_succ,Nat.sub_add_cancel (Multiset.card_pos.mpr k),←pow_add,effective,add_comm]
  rw [nearTest,eval_mul,e,eval_sub,eval_mul,eval_mul,eval_mul,eval_X_pow,f,g,
    reversed_eval v hy,eval_C,nextFactor,p]
  ring

lemma Singular.near (m : Singular s t u w) (k : positive t ≠ 0)
    {a v : ℚ} (hv : v ≠ a) : nearTest a v s t = nearTest a v u w := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1:ℚ)).mono
  intro y hy
  have hi : 1 < y := hy
  have hn := (zero_lt_one.trans hi).ne'
  change eval y _ = eval y _
  rw [near_eval a v hn s t k,near_eval a v hn u w (m.bright k)]
  exact m.clear hn hi.ne' (by rw [mul_div_cancel₀ _ hn]; exact sub_ne_zero.mpr hv)

end D7.State
