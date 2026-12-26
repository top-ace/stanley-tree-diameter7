import D7.RowRecSpan
import D7.Jets

/-!
# The common high multiplicity test from actual row differences

Reduce the cleared cross equation modulo the h-th power of one linear
factor. Over the reals the remaining size product splits, so the two
missing Taylor coefficients trigger the Rolle obstruction.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L M : Multiset ℕ} {h p : ℕ} {f g : Vector}

lemma kernel_degree (hp : h≤L.count p) :
    (kernel L h p).natDegree=L.card-h := by
  have hn : kernel L h p≠0 := by
    intro he
    have eq := kernel_clear L h p hp
    rw [he,mul_zero] at eq
    exact (base_monic L).ne_zero eq.symm
  have he := congrArg natDegree (kernel_clear L h p hp)
  rw [natDegree_mul (pow_ne_zero _ (show lin p ≠ 0 from X_add_C_ne_zero _)) hn,
    natDegree_pow,lin,natDegree_X_add_C,mul_one,base_degree] at he
  omega

lemma kernel_splits (hp : h≤L.count p) :
    ((kernel L h p).map (Rat.castHom ℝ)).Splits := by
  have split : (base L).Splits := by
    rw [base_product]
    apply Splits.prod
    intro i _
    exact (Splits.of_natDegree_le_one (natDegree_X_add_C (i:ℚ)).le).pow _
  have hs : (kernel L h p).Splits := by
    apply Splits.of_dvd split (base_monic L).ne_zero
    exact ⟨lin p^h,by rw [mul_comm,kernel_clear L h p hp]⟩
  exact hs.map _

lemma Relation.local_remainder (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h≤L.count p) (hq : h≤M.count p) :
    ∃ a : ℚ, lin p^h ∣ C (eval 0 (base M)*f p)*kernel L h p +
      C (eval 0 (base L)*g p)*kernel M h p - C a := by
  let P := base L
  let Q := base M
  let U := column L h f
  let V := column M h g
  let a := eval 0 P
  let b := eval 0 Q
  let u := eval 0 U
  let v := eval 0 V
  have hl : lin p^h ∣ U-C (f p)*kernel L h p :=
    (pow_dvd_pow _ hp).trans (remainder_dvd h f (Multiset.count_pos.mp (s.pos.trans_le hp)))
  have hr : lin p^h ∣ V-C (g p)*kernel M h p :=
    (pow_dvd_pow _ hq).trans (remainder_dvd h g (Multiset.count_pos.mp (s.pos.trans_le hq)))
  have hd : lin p^h ∣ (U-C u)*Q+P*(V-C v) :=
    dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ hq).trans factor_dvd) _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ hp).trans factor_dvd) _)
  have hc : (U-C u)*(Q-C b)+(P-C a)*(V-C v)=0 := cross_clear r.cross
  refine ⟨b*u+a*v,?_⟩
  change lin p^h ∣ C (b*f p)*kernel L h p + C (a*g p)*kernel M h p-C (b*u+a*v)
  convert dvd_sub hd (dvd_add (dvd_mul_of_dvd_right hl (C b)) (dvd_mul_of_dvd_right hr (C a))) using 1
  simp only [map_add,map_mul]
  linear_combination -hc

lemma local_taylor {P Q : Poly} {a u v : ℚ}
    (hd : lin p^h ∣ C u*P + C v*Q-C a) (i : ℕ) (hi : 0 < i) (hlt : i<h) :
    (taylor (-(p:ℚ)) P).coeff i*u+(taylor (-(p:ℚ)) Q).coeff i*v=0 := by
  obtain ⟨R,hR⟩ := hd
  have eq : (taylor (-(p:ℚ))) (lin p)=X := by
    rw [lin,map_add,taylor_X,taylor_C,map_neg]
    ring
  have hc := congrArg (taylor (-(p:ℚ))) hR
  rw [map_sub,map_add,taylor_mul,taylor_mul,taylor_mul,taylor_pow,eq,taylor_C,taylor_C,
    taylor_C] at hc
  have hz := congrArg (fun R : Poly => R.coeff i) hc
  rw [coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C,ite_eq_right hi.ne',
    coeff_X_pow_mul',ite_eq_right (not_le.mpr hlt)] at hz
  linear_combination hz

theorem Relation.common_high (r : Relation L M h f g) (s : Sizes L M h)
    (hp : h≤L.count p) (hq : h≤M.count p) (hf : f p≠0)
    (gap : L.card-h+2<h) (long : L.card-h+2≤M.card-h) : False := by
  obtain ⟨a,ha⟩ := r.local_remainder s hp hq
  let φ := Rat.castHom ℝ
  let u := eval 0 (base M)*f p
  let v := eval 0 (base L)*g p
  have hu : φ u ≠ 0 := Rat.cast_ne_zero.mpr (mul_ne_zero (base_at_zero s.right) hf)
  apply D7.Jets.obstruction (p:=(kernel L h p).map φ) (q:=(kernel M h p).map φ)
    (f:=φ u) (g:=φ v) (φ (-(p:ℚ))) (Nat.sub_pos_of_lt s.upper) gap
    (by rw [natDegree_map,kernel_degree hp]) (by rw [natDegree_map,kernel_degree hq]; exact long)
    (kernel_splits hq) hu
  intro i hi lt
  rw [←Polynomial.map_taylor,←Polynomial.map_taylor,coeff_map,coeff_map,smul_eq_mul,
    smul_eq_mul,←map_mul,←map_mul,←map_add,local_taylor ha i hi lt,map_zero]

theorem DifferentData.common_high {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) (hp : p ∈ moving (profile A) (differences A U h))
    (hq : h≤(group B p).card) (gap : A.card-h+2<h) (long : A.card-h+2≤B.card-h) : False := by
  have hm := moving_cost (fun z => (e.relation o z).left) hp
  obtain ⟨_,z,hz⟩ := moving_mem.mp hp
  rw [group_card] at hq
  exact (e.relation o z).common_high (e.sizes o) hm hq hz
    (by rwa [profile_card]) (by rwa [profile_card,profile_card])

end D7.RowRec
