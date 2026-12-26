import D7.StateHeadPole

/-!
# Identifying the unaffected centre among the other positive vertices

The first surviving term at a root of the quiet ordinary message
selects the opposite centre. Vary v on the resulting line and then
put v=0. The surviving power of z recovers the centre label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma select_opposite {p q a b c d : Uni} {v : ℚ} (hv : 0 < v)
    (hp : eval 0 p = 0) (hq : eval 0 q ≠ 0) (he : eval 0 a = eval 0 c)
    (h : p*(a+X*b)+X*q*(a+C v*b) = p*(c+X*d)+X*q*(c+C v*d)) :
    eval 0 b = eval 0 d := by
  have e : p * ((a-c)+X*(b-d)) + X*(q*((a-c)+C v*(b-d))) = 0 := by linear_combination h
  have g := congrArg (fun f : Uni => f.coeff 1) e
  change (_ + _ : Uni).coeff 1 = (0:Uni).coeff 1 at g
  rw [coeff_add,linear_product,coeff_X_mul _ 0,coeff_zero_eq_eval_zero
    (q*((a-c)+C v*(b-d))),coeff_zero] at g
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_sub,hp,he,sub_self,mul_zero,
    zero_mul,zero_add,add_zero] at g
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left hq)).resolve_left hv.ne')

variable {s t u w : Side}

lemma quiet_equal (m : Unmixed s t u w) (x v y z g : Uni) :
    leftState x v y z g s = leftState x v y z g u ∧
    rightState x v y z g s = rightState x v y z g u := by
  simp only [leftState,rightState,ordinaryTerm,m.fixed.directEq,m.fixed.head,m.fixed.rate,
    m.fixed.dark,m.quiet,m.silent,and_self]

lemma selected_equal (m : Unmixed s t u w) {v z g : ℚ} (hv : 0 < v)
    (hz : 1 < z) (he : 2*(1+v)+g=z*(1+g))
    (hp : leftState 0 v 2 z g s=0) (hq : rightState 0 v 2 z g s≠0) :
    rightState 0 v 2 z g t = rightState 0 v 2 z g w := by
  have h := m.compare.core _ _ _ _ _ (transverse_rule hz he)
  obtain ⟨l,r⟩ := quiet_equal m X (C v) (C 2) (C z) (xG z g)
  have hl := (recognize m.compare).mp m.lit
  rw [positive_centres _ _ _ _ _ m.lit.1 m.lit.2,positive_centres _ _ _ _ _ hl.1 hl.2,
    ←l,←r,twoJoin,twoJoin] at h
  have e := mul_left_cancel₀ (C_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)) h
  have ha : leftState 0 v 2 z g t=leftState 0 v 2 z g w := by
    rw [left_null,left_null]
    simp [widths,m.leftFree,m.rightFree]
  rw [←left_special] at hp
  rw [←right_special] at hq
  rw [←left_special,←left_special] at ha
  simpa only [right_special] using select_opposite hv hp hq ha e

def onLine (g : ℚ) : Uni := (C 2*(1+X)+C g)*C (1+g)⁻¹
def targetLine (g : ℚ) (s : Side) :=
  rightState 0 X (C 2) (onLine g) (C g) s

lemma line_at (v g : ℚ) (s : Side) :
    eval v (targetLine g s) = rightState 0 v 2 (eval v (onLine g)) g s := by
  unfold targetLine rightState ordinaryTerm litTerm darkTerm terminalProd starProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma line_point {g : ℚ} (hg : 0 < 1+g) {v : ℚ} (hv : 0 ≤ v) :
    1 < eval v (onLine g) ∧ 2*(1+v)+g = eval v (onLine g)*(1+g) := by
  have e : eval v (onLine g) = (2*(1+v)+g)/(1+g) := by
    simp [onLine,eval_mul,div_eq_mul_inv]
  rw [e,one_lt_div hg,div_mul_cancel₀ _ hg.ne']
  exact ⟨by linarith,rfl⟩

lemma free_origin {s : Side} (hs : zeroRows s=0) (z g : ℚ) :
    rightState 0 0 2 z g s = 2^effective s * z^Trunk.leaves s := by
  unfold rightState ordinaryTerm litTerm
  simp [hs,terminal_null,Multiset.map_const']

theorem Unmixed.other_label (m : Unmixed s t u w) : Trunk.leaves t = Trunk.leaves w := by
  obtain ⟨g,hg,hw⟩ := head_zero_witness m.dark m.quiet
  have e : targetLine g t = targetLine g w := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro v hv
    change 0 < v at hv
    change eval v _ = eval v _
    rw [line_at,line_at]
    obtain ⟨a,b⟩ := line_point hg hv.le
    obtain ⟨c,d⟩ := hw v _ hv (zero_lt_one.trans a)
    exact selected_equal m hv a b c d
  have h := congrArg (eval 0) e
  rw [line_at,line_at,free_origin m.leftFree,free_origin m.rightFree,m.rate] at h
  exact (pow_right_strictMono₀ (line_point hg (le_refl 0)).1).injective
    (mul_left_cancel₀ (by positivity) h)

end D7.State

