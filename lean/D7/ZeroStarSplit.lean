import D7.RowRecStarHead

/-!
# Splitting a known union at a single bare centre

The ordinary product keeps all coefficients. Its first changing
coefficient and the first changing coefficient of the truncated product
differ by precisely the constant term of the star polynomial. Since
the opposite product is monic, its variation has zero top coefficient,
so both first variations vanish.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec

variable {A B U V : RowRec.Side} {b k : ℕ} {z : ℕ → ℚ}

lemma union_linear {P Q a d : Poly} (hp : eval 0 P ≠ 0) {n : ℕ}
    (hq : Q.coeff n=1) (hd : d.coeff n=0)
    (all : Q*a+P*d=0) (top : Q*a.divX+P.divX*d=0) : a=0 ∧ d=0 := by
  have k : Q*C (eval 0 a)+C (eval 0 P)*d=0 := by
    linear_combination all - X*top + Q*undiv a + d*undiv P
  have r := congrArg (fun p : Poly => p.coeff n) k
  simp only [coeff_add,coeff_mul_C,coeff_C_mul,hq,hd,one_mul,mul_zero,add_zero,coeff_zero] at r
  rw [r,map_zero,mul_zero,zero_add] at k
  have e := (mul_eq_zero.mp k).resolve_left (C_eq_zero.not.mpr hp)
  rw [e,mul_zero,add_zero] at all
  exact ⟨(mul_eq_zero.mp all).resolve_left (fun h => by rw [h,coeff_zero] at hq;exact zero_ne_one hq),e⟩

lemma union_first (joint : A+B=U+V) (a : profile A=profile U) (d : profile B=profile V)
    (pos : ∀ p ∈ profile A, 0<p)
    (same : G labels A*F b labels B=G labels U*F b labels V)
    (left : Before k (input z A-input z U)) (right : Before k (input z B-input z V)) :
    jet k (input z A-input z U)=0 ∧ jet k (input z B-input z V)=0 := by
  by_cases eq : k=0
  · subst k
    simp only [jet_sub,jet_base,a,d,sub_self,and_self]
  have e : input z B*(input z A-input z U)+input z U*(input z B-input z V)=0 := by
    have r := congrArg (input z) joint
    rw [input_add,input_add] at r
    linear_combination r
  have r := congrArg (jet k) e
  rw [jet_add,jet_start left,jet_start right,jet_base,jet_base,jet_zero] at r
  let op := transform (displacement z) b
  have h : trim z (input z A)*op (input z B)=trim z (input z U)*op (input z V) := by
    have t := congrArg (Polynomial.map (atLabels (direction z))) same
    simp only [Polynomial.map_mul,labels_G,labels_F] at t
    have u := congrArg (fun p : RowRec.Bi => p.comp (X-1)) t
    rw [mul_comp,mul_comp,←trim_G,←trim_G,F,F,translate_transform,translate_transform] at u
    exact u
  have he : op (input z B)*trim z (input z A-input z U)+
      trim z (input z U)*op (input z B-input z V)=0 := by
    rw [trim_sub,map_sub]
    linear_combination h
  have low : Before k (op (input z B-input z V)) := by
    intro i hi
    exact (first_transform z b i _ (fun j hj => right j (hj.trans hi))).trans (right i hi)
  have t := congrArg (jet k) he
  unfold op at low t
  rw [jet_add,jet_start (trim_before z left),jet_start low,trim_base,trim_first z left,
    first_transform z b k _ right,first_transform z b 0 _ (fun _ e => by omega),
    jet_base,jet_zero] at t
  refine union_linear (a ▸ base_at_zero pos) (n:=B.card) ?_ ?_ r t
  · rw [←profile_card B,←base_degree]
    exact (base_monic _).coeff_natDegree
  · have cards := congrArg Multiset.card d
    rw [profile_card,profile_card] at cards
    rw [jet_sub,coeff_sub,input_bound _ _ _ _ (by omega),input_bound _ _ _ _ (by omega),sub_zero]

theorem split_union (joint : A+B=U+V) (a : profile A=profile U) (d : profile B=profile V)
    (pos : ∀ p ∈ profile A, 0<p)
    (same : G labels A*F b labels B=G labels U*F b labels V) : A=U ∧ B=V := by
  suffices h : A=U from ⟨h,add_left_cancel (h ▸ joint : U+B=U+V)⟩
  by_contra ne
  obtain ⟨z,hz,_⟩ := curve_detects ne ne
  have low (k : ℕ) : jet k (input z A-input z U)=0 ∧ jet k (input z B-input z V)=0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih => exact union_first joint a d pos same (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2)
  apply hz
  ext n k
  have e := congrArg (fun p : Poly => p.coeff n) (low k).1
  rw [jet_coeff,coeff_sub,coeff_sub,coeff_zero] at e
  exact sub_eq_zero.mp e

end D7.Zero
