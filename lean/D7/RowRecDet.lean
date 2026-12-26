import D7.RowRecGraded

/-!
# A denominator-free difference of normalized zero-row products

In H the inside variable w occurs once per terminal and the outside
variable E once per row. The crossed difference is homogeneous,
vanishes at E=0, and detects unequal multisets of nonempty rows.
-/

noncomputable section
open Polynomial OrderDual
namespace D7.RowRec
open SeriesOps (MP)

abbrev FormPair := Polynomial (Polynomial MP)

def formalZed (i : ℕ) : MP := MvPolynomial.X (toDual i)

def translatedZed {R : Type} [CommRing R] (z : ℕ → R) (i : ℕ) := X+C (z i)

def zeroProduct (W : Side) : FormPair := full (translatedZed formalZed) W

def centreDiff {R : Type} [CommRing R] (x : ℕ → R) (W U : Side) :=
  full x W*C ((full x U).coeff 0)-full x U*C ((full x W).coeff 0)

def discrepancy (W U : Side) : FormPair := centreDiff (translatedZed formalZed) W U

lemma translated_linear (c : Row) :
    coordsGrade.fibre 1 (form (translatedZed formalZed) c) := by
  induction c using Multiset.induction_on with
  | empty => rw [form,Multiset.map_zero,Multiset.sum_zero]; exact coordsGrade.polys.zero _
  | cons i c ih =>
    rw [form,Multiset.map_cons,Multiset.sum_cons]
    exact coordsGrade.polys.add (coordsGrade.polys.add coordsGrade.variable
      (coordsGrade.constant (MvPolynomial.isHomogeneous_X _ _))) ih

lemma zeroProduct_linear (W : Side) : coordsGrade.polys.fibre W.card (zeroProduct W) := by
  induction W using Multiset.induction_on with
  | empty =>
    rw [zeroProduct,full,Multiset.map_zero,product,Multiset.map_zero,Multiset.prod_zero,
      Multiset.card_zero]
    exact coordsGrade.polys.polys.one
  | cons c W ih =>
    rw [zeroProduct,full,Multiset.map_cons,product_cons,Multiset.card_cons,add_comm]
    exact coordsGrade.polys.product (coordsGrade.polys.polys.add coordsGrade.polys.variable
      (coordsGrade.polys.constant (translated_linear c))) ih

lemma discrepancy_linear (W U : Side) :
    coordsGrade.polys.fibre (W.card+U.card) (discrepancy W U) := by
  have left := zeroProduct_linear W
  have right := zeroProduct_linear U
  have other := coordsGrade.polys.product right (coordsGrade.polys.constant (left.2 0 (by omega)))
  rw [Nat.sub_zero,add_comm] at other
  exact coordsGrade.polys.polys.sub
    (coordsGrade.polys.product left (coordsGrade.polys.constant (right.2 0 (by omega)))) other

lemma discrepancy_zero (W U : Side) : (discrepancy W U).coeff 0=0 := by
  rw [discrepancy,centreDiff,coeff_sub,coeff_mul_C,coeff_mul_C,mul_comm,sub_self]

lemma translated_inj : Function.Injective (form (translatedZed formalZed)) := by
  let φ : MP →+* Poly := MvPolynomial.eval₂Hom C (fun i => curve (ofDual i))
  let ψ := φ.comp (evalRingHom (0:MP))
  have h : ψ ∘ translatedZed formalZed=curve := by
    funext i
    simp [translatedZed,formalZed,ψ,φ]
  intro c d e
  apply curve_injective
  have k := congrArg ψ e
  rwa [specialize_form,specialize_form,h] at k

lemma zeroProduct_constant {W : Side} (h : Seat.Positive W) : (zeroProduct W).coeff 0≠0 := by
  induction W using Multiset.induction_on with
  | empty => simp [zeroProduct,full,product]
  | cons c W ih =>
    rw [zeroProduct,full,Multiset.map_cons,product_cons,coeff_zero_eq_eval_zero,eval_mul,
      ←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero]
    apply mul_ne_zero _ (ih fun d hd => h _ (Multiset.mem_cons_of_mem hd))
    rw [coeff_add,coeff_X_zero,zero_add,coeff_C_zero]
    intro z
    exact Multiset.card_pos.mp (h c (Multiset.mem_cons_self ..)) (translated_inj
      (z.trans (by simp [form])))

lemma zeroProduct_monic (W : Side) : (zeroProduct W).Monic := product_monic _

theorem discrepancy_ne {W U : Side} (hu : Seat.Positive U) (ne : W≠U) :
    discrepancy W U≠0 := by
  intro h
  change zeroProduct W*C ((zeroProduct U).coeff 0)-
    zeroProduct U*C ((zeroProduct W).coeff 0)=0 at h
  rw [sub_eq_zero] at h
  have e := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    (zeroProduct_monic W).leadingCoeff,(zeroProduct_monic U).leadingCoeff,one_mul,one_mul] at e
  rw [←e] at h
  have eq := mul_right_cancel₀ (C_ne_zero.mpr (zeroProduct_constant hu)) h
  exact ne (Multiset.map_injective translated_inj (product_injective eq))

end D7.RowRec
