import D7.StateSwitch
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reading the terminal rows from their marked factors

Reflection turns a product of 1+Xc into a monic product of X+c.
The value at T=0 determines the original leaf label. The value
at T=-1 then removes the terminal normalization.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def linearList {K : Type} [CommRing K] (l : Multiset K) := (l.map fun c => 1+X*C c).prod

lemma reflect_product {K : Type} [CommRing K] [IsDomain K] (l : Multiset K) :
    reflect l.card (RowRec.product l) = linearList l := by
  induction l using Multiset.induction_on with
  | empty => simp [linearList,RowRec.product,reflect_one]
  | cons c l ih =>
    have h : reflect 1 (X+C c) = 1+X*C c := by
      have e : reflect 1 (X:K[X]) = 1 := by
        simp
      rw [reflect_add,e,reflect_C,pow_one,mul_comm]
    rw [Multiset.card_cons,add_comm l.card,RowRec.product_cons,
      reflect_mul _ _ (natDegree_X_add_C _).le (RowRec.product_degree _).le,h,ih]
    simp [linearList]

lemma linearList_inj {K : Type} [CommRing K] [IsDomain K] {s t : Multiset K}
    (hc : s.card=t.card) (he : linearList s=linearList t) : s=t := by
  rw [←reflect_product,←reflect_product,hc] at he
  apply RowRec.product_injective
  have h := congrArg (reflect t.card) he
  rwa [reflect_reflect,reflect_reflect] at h

lemma comp_inj {K : Type} [CommRing K] [IsDomain K] (r : K[X]) (hr : 0 < r.natDegree) :
    Function.Injective (compRingHom r) := by
  intro f g h
  have e : (f-g).comp r = 0 := by
    change compRingHom r (f-g) = _
    rw [_root_.map_sub,h,sub_self]
  rcases comp_eq_zero_iff.mp e with h0|⟨_,he⟩
  · exact sub_eq_zero.mp h0
  have k := congrArg Polynomial.natDegree he
  rw [natDegree_C] at k
  omega

def power3 (i : ℕ) : ℚ := 3^i

lemma term_as_comp (r : Uni) (c : Row) :
    terminalProd r sampleZ c = compRingHom r (linearList (c.map power3)) := by
  have e : compRingHom r X = X.comp r := rfl
  have f (a : ℚ) : compRingHom r (C a) = C a := C_comp
  simp only [terminalProd,sampleZ,linearList,map_multiset_prod,Multiset.map_map,
    Function.comp_def,_root_.map_add,_root_.map_one,_root_.map_mul,power3,f,
    _root_.map_pow,e,X_comp]

lemma residue_mark {L : ℕ} (hL : 0 < L) (j : Tag) :
    eval (-1) (terminalRatio L j.2) = (terminalUnit j.2)⁻¹ := by
  have he : eval (-1) (stretchV L) = 0 := by simp [stretchV,eval_mul,eval_pow,hL.ne']
  rw [terminalRatio,eval_mul,eval_C,terminal_eval_at,he]
  simp [terminalProd,Multiset.map_const']

lemma mark_inj {L : ℕ} (hL : 0 < L) {j k : Tag} (hc : j.2.card=k.2.card)
    (h : mark L j=mark L k) : j=k := by
  have e := congrArg (eval 0) h
  rw [mark_zero,mark_zero] at e
  have h1 := seed_inj e
  rw [mark,mark,h1] at h
  have eq := mul_left_cancel₀ (C_ne_zero.mpr (seed_pos _).ne') h
  have h2 := congrArg (eval (-1)) eq
  rw [residue_mark hL j,residue_mark hL k,inv_inj] at h2
  rw [terminalRatio,terminalRatio,h2,term_as_comp,term_as_comp] at eq
  have hp : 0 < (stretchV L).natDegree := by
    rw [stretchV,natDegree_C_mul (by norm_num : (2:ℚ)≠0),natDegree_pow]
    rw [show (1+X:Uni).natDegree=1 by rw [add_comm]; simp,mul_one]
    exact hL
  have h3 := comp_inj _ hp (mul_left_cancel₀ (C_ne_zero.mpr
    (inv_ne_zero (unit_positive _).ne')) eq)
  have he := linearList_inj (by rw [Multiset.card_map,Multiset.card_map,hc]) h3
  exact Prod.ext h1 (Multiset.map_injective (f:=power3)
    (pow_right_strictMono₀ (show (1:ℚ)<3 by norm_num)).injective he)

end D7.State

