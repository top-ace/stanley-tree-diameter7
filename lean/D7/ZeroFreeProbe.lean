import D7.ZeroFreeZero
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Extracting each truncated positive row by a two-variable test

Put μ₀=1, μ₁=0 and μⱼ=u vʲ for j≥2. Each mean then has the form
1+u F(v), where F contains the coefficients of degrees at least two.
Reflection at the number of rows recovers the monic product in u,
even for zero F and repeated F.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {K : Type} [CommRing K]

def scan (K : Type) [CommRing K] (i : ℕ) : Outer K :=
  if i = 0 then 1 else if i = 1 then 0 else C (X^i)*X

def embedTwo (K : Type) [CommRing K] : K →+* Outer K := C.comp C

def upperTerms (f : Polynomial K) := f - C (f.coeff 0) - C (f.coeff 1)*X
def upperRow (s : K) (c : Row) := upperTerms (rowForm s c)

lemma scan_unit (K : Type) [CommRing K] : unitMoments (scan K) := by
  simp [unitMoments,scan]

lemma scan_apply (f : Polynomial K) :
    Hub.functional (scan K) (f.map (embedTwo K)) = embedTwo K (f.coeff 0) + C (upperTerms f)*X := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,map_add,hp,hq]
    simp only [upperTerms,coeff_add,map_add,map_sub,map_mul]
    ring
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,Hub.scalar,Hub.on_power]
    by_cases z : n=0
    · subst n
      simp [scan,upperTerms,coeff_C]
    by_cases l : n=1
    · subst n
      simp [scan,upperTerms]
    simp only [scan,ite_eq_right z,ite_eq_right l,upperTerms,coeff_C_mul_X_pow,
      ite_eq_right (Ne.symm z),ite_eq_right (Ne.symm l),map_zero,sub_zero,zero_mul,
      zero_add,embedTwo,RingHom.comp_apply,map_mul,map_pow]
    ring

lemma row_constant (s : K) (c : Row) : (rowForm s c).coeff 0 = 1 := by
  simp [rowForm,coeff_zero_eq_eval_zero,eval_multiset_prod,linearTip,eval_mul]

lemma scanned_mean (s : K) (c : Row) :
    rowMean (embedTwo K s) (scan K) c = 1 + C (upperRow s c)*X := by
  rw [rowMean,←map_rowForm,scan_apply,row_constant,map_one,upperRow]

def affineList (m : Multiset K) := (m.map fun v => 1+C v*X).prod

lemma affine_cons (v : K) (m : Multiset K) :
    affineList (v ::ₘ m) = (1+C v*X) * affineList m := by simp [affineList]

lemma affine_degree [IsDomain K] (m : Multiset K) : (affineList m).natDegree ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp [affineList]
  | cons v m ih =>
    rw [affine_cons,Multiset.card_cons]
    apply natDegree_mul_le.trans
    have h := (natDegree_C_mul_le v (X:Polynomial K)).trans_eq natDegree_X
    have k := natDegree_add_le (1:Polynomial K) (C v*X)
    rw [natDegree_one] at k
    omega

lemma affine_reflect [IsDomain K] (m : Multiset K) :
    reflect m.card (affineList m) = RowRec.product m := by
  induction m using Multiset.induction_on with
  | empty => simp [affineList,reflect_one,RowRec.product]
  | cons v m ih =>
    have h : (1+C v*X).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)
    rw [Multiset.card_cons,add_comm,affine_cons,reflect_mul _ _ h (affine_degree m),ih,
      reflect_add,reflect_one,pow_one,RowRec.product_cons]
    have e : reflect 1 (C v*X) = C v := by
      simp
    rw [e]

lemma affine_identify [IsDomain K] {m n : Multiset K} (h : m.card=n.card)
    (eq : affineList m = affineList n) : m=n := by
  apply RowRec.product_injective
  rw [← affine_reflect,← affine_reflect,eq,h]

lemma mean_as_list (s : K) (a : Trunk.Side) :
    meanProduct (embedTwo K s) (scan K) a = affineList ((brightRows a).map (upperRow s)) := by
  have h := funext (scanned_mean s)
  rw [meanProduct,h,affineList,Multiset.map_map]
  rfl

lemma mean_from_equal [IsDomain K] {a b c d : Trunk.Side} (s : K)
    (e : Aligned a b c d)
    (h : meanProduct (embedTwo K s) (scan K) a * meanProduct (embedTwo K s) (scan K) b =
      meanProduct (embedTwo K s) (scan K) c * meanProduct (embedTwo K s) (scan K) d) :
    (brightRows a + brightRows b).map (upperRow s) = (brightRows c + brightRows d).map (upperRow s) := by
  have k (t : Trunk.Side) : (brightRows t).card = (posStars t).card := by
    simp [brightRows,Deck.bright,posStars]
  apply affine_identify
  · have l := e.headA
    have r := e.headB
    rw [active_count,active_count,e.sizesA] at l
    rw [active_count,active_count,e.sizesB] at r
    rw [Multiset.card_map,Multiset.card_map,Multiset.card_add,Multiset.card_add,k,k,k,k,
      add_right_cancel l,add_right_cancel r]
  simp only [mean_as_list,affineList] at h
  simpa only [affineList,Multiset.map_add,Multiset.prod_add] using h

theorem upper_rows {a b c d : Trunk.Side} (m : Trunk.Match a b c d)
    (e : Aligned a b c d) (n : nu a b = 2) :
    (brightRows a + brightRows b).map (upperRow (0:ℚ)) =
      (brightRows c + brightRows d).map (upperRow (0:ℚ)) := by
  apply mean_from_equal _ e
  rw [map_zero]
  exact mean_invariant m e n (scan_unit _)

end D7.Zero
