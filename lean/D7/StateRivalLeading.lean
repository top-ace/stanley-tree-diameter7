import D7.StateThird

/-!
# Leading coefficient at the zero centre

Both ordinary states of the zero centre contribute zero at the
candidate degree, since the opposite centre has effective degree
zero. The third state gives the surviving row difference.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side} {j : Tag} (a b y : ℚ)

lemma bare_lit (h : effective w=0) : litCount w = 0 := by
  obtain ⟨d,p⟩ := bare_parts h
  simp [litCount,d,p]

lemma bare_scale (h : effective w=0) : sideScale a b y w = darkScale a b y w := by
  simp [sideScale,litScale,(bare_parts h).2]

lemma bare_value (h : effective w=0) :
    eval 0 (unselected a b y w) = darkScale a b y w ∧
    eval 0 (selected a b y w) = darkScale a b y w := by
  rw [unselected_zero,selected_zero,bare_scale a b y h,(bare_parts h).1,h]
  simp [residue]

lemma ordinary_vanish (h : effective w=0) (u : Side) :
    eval 0 (treePulse a b y u w) = 0 := by
  have e : centreFactor a b y w = 0 := by simp [centreFactor,h,(bare_parts h).1,residue]
  rw [treePulse_zero,e,mul_zero]

lemma lit_replacement (h : Alternative s t u w j) :
    litCount u = (direct u).card + j.2.card := by
  simp [litCount,h.single]

lemma scale_replacement (h : Alternative s t u w j) :
    darkScale a b y s * darkScale a b y t =
      (y*b-a) * (y-1)^((direct u).card+1) * darkScale a b y w := by
  have e := congrArg Multiset.card h.widths_eq
  rw [Multiset.card_add,Multiset.card_cons] at e
  simp only [darkScale,dark_total,←zero_widths]
  rw [mul_mul_mul_comm,←pow_add,←pow_add,e,h.counts,h.degree_eq,pow_add,pow_succ]
  ring

def alternatePulse (u w : Side) (j : Tag) :=
  X^(direct u).card * (C y * treePulse a b y u w) +
    shiftG a b y * (starProd (pulse a) (C y) (1+X) (direct u) * reducedThird a b y j) *
      (C y * unselected a b y w + pulse a * selected a b y w)

lemma alternative_reduce (h : Alternative s t u w j) :
    deformation a b y u w = X^j.2.card * alternatePulse a b y u w j := by
  rw [deformation,extra_formula _ _ _ _ _ h.kept,extraTree,alternative_third a b y h,
    unselected_reduce,selected_reduce,unselected_reduce,selected_reduce,lit_replacement h,
    bare_lit h.lone,pow_zero,one_mul,one_mul,pow_add,alternatePulse,twoJoin,treePulse,
    centrePulse,centrePulse]
  ring

theorem alternative_leading (h : Alternative s t u w j) (ha : direct s = 0) :
    (deformation a b y u w).coeff j.2.card =
      y * (darkScale a b y s * darkScale a b y t) *
        (residue a j.2 - y^(direct t).card * residue b j.2) := by
  obtain ⟨a₀,a₁⟩ := bare_value a b y h.lone
  rw [alternative_reduce a b y h,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_eval_zero,alternatePulse,eval_add,eval_mul,eval_mul (p:=C y),
    ordinary_vanish a b y h.lone,mul_zero,mul_zero,zero_add,scale_replacement a b y h]
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_one,a₀,a₁,shiftG,
    star_at_zero,third_constant a b y h ha,pow_succ]
  rw [pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  ring

lemma first_lit_count (h : Alternative s t u w j) (ha : direct s=0) :
    litCount s + litCount t + 1 = j.2.card := by
  simp [litCount,h.size,h.first,h.second,ha]

lemma first_effective (h : Alternative s t u w j) (ha : direct s=0) :
    effective s=0 ∧ effective t=(direct t).card := by
  simp [effective,h.first,h.second,ha]

theorem rival_identity (h : Alternative s t u w j) (ha : direct s=0)
    (hy : y ≠ 0) (hy' : y ≠ 1) (hg : y*b-a ≠ 0) :
    nextFactor a b y s t =
      (y*b-a) * (residue a j.2 - y^(direct t).card * residue b j.2) := by
  have hp (r : Side) : darkScale a b y r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ (sub_ne_zero.mpr hy'))
  have e := next_coefficient a b y h.left h.right (first_effective h ha).1
  rw [first_lit_count h ha,deformation_eq a b y h.compare,alternative_leading a b y h ha,
    sideScale,litScale,h.second,Multiset.map_zero,Multiset.prod_zero,one_mul] at e
  apply mul_left_cancel₀ (mul_ne_zero hy (mul_ne_zero (hp s) (hp t)))
  linear_combination -e

end D7.State

