import D7.RowRecFlow
import D7.Uniform

/-!
# Excluding a uniform shorter profile in orders three and four

The two-radii identity is obtained by evaluating the cleared comparison
at complex points. Every entry of the larger profile occurs with its
actual multiplicity in the product.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {U : Poly}

lemma uniform_base (hL : L.count p=L.card) : base L=lin p^L.card := by
  have ho : others L p=0 := Multiset.filter_eq_nil.mpr
    (fun q hq => not_not.mpr (Multiset.count_eq_card.mp hL q hq).symm)
  rw [base_split L p,ho,hL,show base 0=1 by simp [base,product],mul_one]

lemma uniform_kernel (hL : L.count p=L.card) (hh : h≤L.card) :
    kernel L h p=lin p^(L.card-h) := by
  apply kernel_top (hh.trans hL.ge)
  rw [uniform_base hL,←pow_add,Nat.add_sub_of_le hh]

def atComplex (w : ℂ) : Poly →+* ℂ :=
  (evalRingHom w).comp (mapRingHom (Rat.castHom ℂ))

lemma complex_lin (w : ℂ) (p : ℕ) : atComplex w (lin p)=w+p := by
  change eval w ((lin p).map (Rat.castHom ℂ))=_
  rw [lin,Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C]
  exact congrArg (w+·) (Rat.cast_natCast p)

lemma complex_const (w : ℂ) (P : Poly) : atComplex w (C (eval 0 P)) = atComplex 0 P := by
  change eval w ((C (eval 0 P)).map (Rat.castHom ℂ))=eval 0 (P.map (Rat.castHom ℂ))
  rw [map_C,eval_C,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,coeff_map]

lemma complex_base (w : ℂ) (M : Multiset ℕ) :
    atComplex w (base M)=∏ i : Fin M.toList.length, (w+(M.toList.get i:ℂ)) := by
  have h : M=↑(List.ofFn M.toList.get) := by rw [List.ofFn_get,Multiset.coe_toList]
  have e : base M=(M.map lin).prod := by rw [base,product,Multiset.map_map]; rfl
  rw [e,_root_.map_multiset_prod,Multiset.map_map]
  conv_lhs => rw [h,Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  exact complex_lin w _

lemma force_uniform (ord : h=3 ∨ h=4) (lower : h<L.card) (upper : L.card≤2*h-1)
    (pos : 0<p) (positive : ∀ q∈M, 0<q) (hL : L.count p=L.card)
    (e : Flow (base L).divX (kernel L h p).divX (base M) U) :
    ∀ q∈M, p=q := by
  obtain ⟨_,_,_,j,Z,_,he⟩ := e
  let R := C (eval 0 (base M)*j)-Z
  have eq : (kernel L h p-C (eval 0 (kernel L h p)))*(base M-C (eval 0 (base M))) =
      (base L-C (eval 0 (base L)))*R := by
    rw [←undiv (kernel L h p),←undiv (base L)]
    unfold R
    linear_combination X*he
  let t := fun i : Fin M.toList.length => (M.toList.get i:ℝ)
  have ht (i) : 0<t i := Nat.cast_pos.mpr
    (positive _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hc : Uniform.cross (m:=L.card) (d:=L.card-h) (p:ℝ) t (fun w => atComplex w R) := by
    intro w
    have ew := congrArg (atComplex w) eq
    rw [uniform_kernel hL lower.le,uniform_base hL] at ew
    simp only [map_mul,map_sub,complex_const,map_pow,complex_lin,complex_base,zero_add] at ew
    simpa only [t,Complex.ofReal_natCast] using ew
  have all := Uniform.low_orders ord lower upper (Nat.cast_pos.mpr pos) ht hc
  intro q hq
  have hm : q ∈ List.ofFn M.toList.get := by rw [List.ofFn_get]; exact Multiset.mem_toList.mpr hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact Nat.cast_injective (R:=ℝ) (all i).symm

variable {A B W V : Side}

theorem Narrow.not_uniform (e : Narrow A B W V h p) (ord : h=3 ∨ h=4) :
    (profile A).count p≠A.card := by
  intro hA
  rw [←profile_card A] at hA
  have pos := e.data.positiveA p (moving_mem.mp e.onLeft).1
  have hB := force_uniform ord (by rw [profile_card]; exact e.order.upper)
    (by rw [profile_card]; exact e.higher ord) pos e.data.positiveB hA e.flow
  have sub : totalSizes A B W V h ⊆ {p} := by
    intro q hq
    rw [Finset.mem_singleton]
    exact ((Multiset.mem_add.mp (moving_mem.mp hq).1).elim
      (Multiset.count_eq_card.mp hA q) (hB q)).symm
  have small := Finset.card_le_card sub
  rw [Finset.card_singleton] at small
  have hc := (e.data.budgets e.order).2.1
  change A.card-h+rho (differences A W h) (differences B V h) ≤ (totalSizes A B W V h).card at hc
  rw [e.rank] at hc
  have := e.order.upper
  omega

theorem Narrow.not_three (e : Narrow A B W V 3 p) : False :=
  e.not_uniform (Or.inl rfl) (Profiles.third e.feasible (e.higher (Or.inl rfl))).1

end D7.RowRec
