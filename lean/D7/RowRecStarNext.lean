import D7.RowRecStarPlacement

/-!
# The subleading coefficient of the two row factors

The change of basis preserves monicity and shifts the subleading
coefficient by a fixed amount. This is needed only when at least two
spokes are present.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type*} [CommRing R] [Nontrivial R]
variable (x : ℕ → R) (h : ℕ) {P : R[X]}

lemma star_transform (m : P.Monic) :
    (transform x h P).Monic ∧ (transform x h P).natDegree=P.natDegree := by
  have a : (transform x h P).natDegree≤P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [transform_apply,coeff_sum,sum_def]
    exact Finset.sum_eq_zero fun j hj => by
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by
        rw [rising_degree]; exact (le_natDegree_of_mem_supp _ hj).trans_lt hk),mul_zero]
  have b : (transform x h P).coeff P.natDegree=1 := by
    rw [transform_top x h m.ne_zero,m.coeff_natDegree]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ a b,
    natDegree_eq_of_le_of_coeff_ne_zero a (b.trans_ne one_ne_zero)⟩

lemma star_next (m : P.Monic) :
    (transform x h P).nextCoeff = (rising x h P.natDegree).nextCoeff + P.nextCoeff := by
  have d := (star_transform x h m).2
  have r := rising_degree x h P.natDegree
  by_cases hn : P.natDegree=0
  · rw [nextCoeff_eq_zero.mpr (.inl (d.trans hn)),nextCoeff_eq_zero.mpr (.inl (r.trans hn)),
      nextCoeff_eq_zero.mpr (.inl hn),zero_add]
  have p := Nat.pos_of_ne_zero hn
  rw [nextCoeff_of_natDegree_pos (d.symm ▸ p),nextCoeff_of_natDegree_pos (p.trans_eq r.symm),
    nextCoeff_of_natDegree_pos p,d,r]
  have sub : P.support ⊆ Finset.range (P.natDegree+1) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_mem_supp _ hi))
  rw [transform_apply,sum_eq_of_subset _ (by simp) sub,Finset.sum_range_succ,m.coeff_natDegree,
    map_one,one_mul,coeff_add,add_comm]
  congr 1
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem (P.natDegree-1) (Finset.mem_range.mpr (by omega))]
  · have e := (rising_monic x h (P.natDegree-1)).coeff_natDegree
    rw [rising_degree] at e
    rw [coeff_C_mul,e,mul_one]
  intro j hj ne
  have lt := Finset.mem_range.mp hj
  rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=rising x h j) (by rw [rising_degree];omega),mul_zero]

lemma star_division (m : P.Monic) (p : 0<P.natDegree) :
    P.divX.Monic ∧ P.divX.natDegree=P.natDegree-1 := by
  have a : P.divX.natDegree≤P.natDegree-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_divX,coeff_eq_zero_of_natDegree_lt (by omega)]
  have b : P.divX.coeff (P.natDegree-1)=1 := by
    rw [coeff_divX,Nat.sub_add_cancel p,m.coeff_natDegree]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ a b,
    natDegree_eq_of_le_of_coeff_ne_zero a (b.trans_ne one_ne_zero)⟩

lemma star_div_next (m : P.Monic) (p : 2≤P.natDegree) :
    P.divX.nextCoeff=P.nextCoeff := by
  have d := (star_division m (by omega)).2
  rw [nextCoeff_of_natDegree_pos (p:=P.divX) (by omega),nextCoeff_of_natDegree_pos (by omega),d,
    coeff_divX,Nat.sub_add_cancel (by omega)]

omit [Nontrivial R] in
lemma star_full_next (W : Side) : (full x W).nextCoeff = form x W.sum := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product,form,nextCoeff]
  | cons c W ih =>
    rw [full,Multiset.map_cons,product_cons,Monic.nextCoeff_mul (monic_X_add_C _) (product_monic _),
      nextCoeff_X_add_C,←full,ih,Multiset.sum_cons]
    simp [form]

end D7.RowRec
