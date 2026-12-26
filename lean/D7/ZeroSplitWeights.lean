import D7.ZeroSplitUnique

/-!
# When do the centre weights coincide?

After a = (Y−z)/(z−1) the comparison can be made in F[Y].
Constant terms determine the head exponent. At a least remaining
weight p the coefficient of Y^p sees its exact multiplicity, with
multiplier 1+a(0), which never vanishes. Cancelling one occurrence
at a time covers repeated weights.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] {z : F}

def columnProduct (A : Polynomial F) (M : Weights) :=
  (M.map fun j => 1+A*X^j).prod

lemma column_cons (A : Polynomial F) (p : ℕ) (M : Weights) :
    columnProduct A (p ::ₘ M) = (1+A*X^p) * columnProduct A M := by
  simp [columnProduct]

lemma column_unit (A : Polynomial F) {M : Weights} (hm : Positive M) :
    eval 0 (columnProduct A M) = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [columnProduct]
  | cons p M ih =>
    have hp := hm p (Multiset.mem_cons_self _ _)
    have hs : Positive M := fun i hi => hm i (Multiset.mem_cons_of_mem hi)
    rw [column_cons,eval_mul,ih hs]
    simp [eval_mul,eval_pow,zero_pow hp.ne']

lemma column_coeff (A B : Polynomial F) {p : ℕ} (hp : 0 < p) (hB : eval 0 B=1)
    {M : Weights} (hm : ∀ j ∈ M, p ≤ j) :
    (columnProduct A M * B).coeff p = B.coeff p + M.count p * eval 0 A := by
  induction M using Multiset.induction_on with
  | empty => simp [columnProduct]
  | cons j M ih =>
    have hj := hm j (Multiset.mem_cons_self _ _)
    have hs : ∀ i ∈ M, p ≤ i := fun i hi => hm i (Multiset.mem_cons_of_mem hi)
    have hv : eval 0 (columnProduct A M) = 1 := column_unit A fun i hi => hp.trans_le (hs i hi)
    rw [column_cons, mul_assoc, add_mul, one_mul, coeff_add,ih hs,
      mul_right_comm A (X^j),coeff_mul_X_pow',Multiset.count_cons]
    by_cases eq : p=j
    · subst j
      rw [ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,eval_mul,eval_mul,hv,hB]
      simp
      ring
    rw [ite_eq_right (by omega : ¬j≤p),ite_eq_right eq]
    simp

lemma cross_low (A B : Polynomial F) {p : ℕ} (hp : 0 < p)
    {M N : Weights} (hm : ∀ j ∈ M, p ≤ j) (hn : ∀ j ∈ N, p ≤ j) :
    (columnProduct A M * columnProduct B N).coeff p =
      N.count p * eval 0 B + M.count p * eval 0 A := by
  rw [column_coeff A _ hp (column_unit B (fun i hi => hp.trans_le (hn i hi))) hm]
  have e := column_coeff B 1 hp eval_one hn
  rw [mul_one,coeff_one,ite_eq_right hp.ne',zero_add] at e
  rw [e]

lemma column_count [CharZero F] (hz : z ≠ 1) {p : ℕ} (hp : 0 < p)
    {M N : Weights} (hm : ∀ j ∈ M, p ≤ j) (hn : ∀ j ∈ N, p ≤ j)
    (h : columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M) : M.count p = N.count p := by
  have e := congrArg (fun f : Polynomial F => f.coeff p) h
  rw [cross_low _ _ hp hm hn, cross_low _ _ hp hn hm,eval_neg,eval_one] at e
  apply Nat.cast_injective (R:=F)
  apply mul_right_cancel₀ (tilt_constant hz)
  linear_combination -e

lemma column_cancel {p : ℕ} (hp : 0 < p) {M N : Weights}
    (h : columnProduct (-1) (p ::ₘ M) * columnProduct (tiltPoly z) (p ::ₘ N) =
      columnProduct (-1) (p ::ₘ N) * columnProduct (tiltPoly z) (p ::ₘ M)) :
    columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M := by
  have ne : (1 + (-1 : Polynomial F)*X^p) ≠ 0 := by
    simpa only [onPoly,neg_one_mul,← sub_eq_add_neg] using (on_ne F hp)
  rw [column_cons,column_cons,column_cons,column_cons] at h
  apply mul_left_cancel₀ (mul_ne_zero ne (off_ne z hp))
  rw [offPoly]
  linear_combination h

lemma column_recover [CharZero F] (hz : z ≠ 1) {M N : Weights} (hm : Positive M)
    (hn : Positive N) (h : columnProduct (-1) M * columnProduct (tiltPoly z) N =
      columnProduct (-1) N * columnProduct (tiltPoly z) M) : M = N := by
  suffices k : ∀ d, ∀ U V : Weights, U.card + V.card ≤ d → Positive U → Positive V →
      columnProduct (-1) U * columnProduct (tiltPoly z) V =
        columnProduct (-1) V * columnProduct (tiltPoly z) U → U=V from
    k _ _ _ le_rfl hm hn h
  intro d
  induction d with
  | zero =>
    intro U V hc _ _ _
    rw [Multiset.card_eq_zero.mp (show U.card=0 by omega),
      Multiset.card_eq_zero.mp (show V.card=0 by omega)]
  | succ d ih =>
    intro U V hc hu hv eq
    by_cases he : U+V=0
    · have e := congrArg Multiset.card he
      rw [Multiset.card_add,Multiset.card_zero,Nat.add_eq_zero_iff] at e
      rw [Multiset.card_eq_zero.mp e.1,Multiset.card_eq_zero.mp e.2]
    obtain ⟨p,hp,least⟩ := Multiset.exists_min_image id he
    have hpos : 0 < p := (Multiset.mem_add.mp hp).elim (hu p) (hv p)
    have same := column_count hz hpos
      (fun j hj => least j (Multiset.mem_add.mpr (.inl hj)))
      (fun j hj => least j (Multiset.mem_add.mpr (.inr hj))) eq
    have h₁ : p ∈ U := (Multiset.mem_add.mp hp).elim id fun h₂ =>
      Multiset.count_pos.mp (same.symm ▸ Multiset.count_pos.mpr h₂)
    have h₂ : p ∈ V := Multiset.count_pos.mp (same ▸ Multiset.count_pos.mpr h₁)
    obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem h₁
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem h₂
    rw [Multiset.card_cons,Multiset.card_cons] at hc
    exact (Multiset.cons_inj_right _).mpr (ih U V (by omega)
      (fun j hj => hu _ (Multiset.mem_cons_of_mem hj))
      (fun j hj => hv _ (Multiset.mem_cons_of_mem hj)) (column_cancel hpos eq))

lemma initial_power {m n : ℕ} {A B : Polynomial F} (ha : eval 0 A = 1) (hb : eval 0 B = 1)
    (h : X^m * A = X^n * B) : m=n ∧ A=B := by
  have l : n ≤ m := State.exact_order (by rw [ha]; exact one_ne_zero) h
  have r : m ≤ n := State.exact_order (by rw [hb]; exact one_ne_zero) h.symm
  have e := le_antisymm r l
  subst n
  exact ⟨rfl,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h⟩

lemma plain_column (z : F) (s : Trunk.Side) :
    plain (varY F) (tilt z) s = embedY F (columnProduct (tiltPoly z) (widths s)) := by
  have e : offFactor (varY F) (tilt z) = fun p => embedY F (1+tiltPoly z*X^p) :=
    funext (off_embed z)
  simp only [plain,offWeight,e,columnProduct,map_multiset_prod,Multiset.map_map]
  rfl

lemma chosen_column (F : Type) [Field F] (s : Trunk.Side) :
    chosen (varY F) s = embedY F (X^Trunk.degree s * columnProduct (-1) (widths s)) := by
  have e : onFactor (varY F) = fun p => embedY F (1-X^p) := funext (on_embed F)
  simp only [chosen,onWeight,e,columnProduct,map_mul,map_pow,map_multiset_prod,Multiset.map_map,
    Function.comp_def,neg_one_mul,← sub_eq_add_neg]
  rfl

theorem centre_equal_iff [CharZero F] (hz : z ≠ 1) (s t : Trunk.Side) :
    centreW (varY F) (tilt z) s t = centreW (varY F) (tilt z) t s ↔
      Trunk.degree s = Trunk.degree t ∧ widths s = widths t := by
  constructor
  · intro eq
    have ne : tilt z ≠ 0 := embedY_ne (tilt_ne hz)
    have e := centre_difference (varY F) (tilt z) s t
    rw [eq,sub_self] at e
    have k := sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left ne)
    rw [chosen_column,chosen_column,plain_column,plain_column,← map_mul,← map_mul] at k
    have u := embedY_inj F k
    rw [mul_assoc,mul_assoc] at u
    have one (v w : Trunk.Side) :
        eval 0 (columnProduct (-1) (widths v) * columnProduct (tiltPoly z) (widths w)) = 1 := by
      rw [eval_mul,column_unit _ (widths_positive v),column_unit _ (widths_positive w),one_mul]
    obtain ⟨d,f⟩ := initial_power (one s t) (one t s) u
    exact ⟨d,column_recover hz (widths_positive s) (widths_positive t) f⟩
  rintro ⟨h₁,h₂⟩
  simp [centreW,chosen,plain,h₁,h₂]

end D7.Zero
