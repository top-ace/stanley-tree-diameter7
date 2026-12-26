import D7.RowRecTopMatrix

/-!
# The value of the bare head at the residue

For rows of size p, translating all coordinates by -r translates every
linear factor by -pr. The remaining coefficient at X is the derivative
of the unshifted monic product at -pr.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {R : Type} [CommRing R] {W U : Side} {p n : ℕ}

lemma full_shift (sw : rowsOf p W) (x : ℕ → R) (r : R) :
    full (fun i => x i-r) W=taylor (-(p*r)) (full x W) := by
  induction W using Multiset.induction_on with
  | empty => simp [full,product]
  | cons c W ih =>
    have cons (z : ℕ → R) : full z (c ::ₘ W)=(X+C (form z c))*full z W := by
      rw [full,Multiset.map_cons,product_cons]; rfl
    rw [cons,cons,ih sw.tail,taylor_mul,map_add,taylor_X,taylor_C,form_shift,
      sw c (Multiset.mem_cons_self ..),map_sub,map_neg]
    ring

lemma coeff_comp_linear (Q : R[X]) (a : R) (i : ℕ) :
    (Q.comp (C a*X)).coeff i = Q.coeff i*a^i := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,add_mul]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
      ←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

lemma divisor_poly (P : UnitsAt R) (sw : rowsOf p W) :
    divisor P.up X W=(derivative (full (ratios P) W)).comp (C (-(p:R))*X) := by
  rw [divisor,show shiftedRatios P.up X=(fun i => ratios P.up i-X) from rfl,
    full_shift sw,ratios_up,←specialize_full,taylor_coeff_one,derivative_map,
    show -((p:R[X])*X)=C (-(p:R))*X by simp,eval_map]
  rfl

lemma divisor_coeff (P : UnitsAt R) (sw : rowsOf p W) (i : ℕ) :
    (divisor P.up X W).coeff i =
      (full (ratios P) W).coeff (i+1)*((i:R)+1)*(-(p:R))^i := by
  rw [divisor_poly P sw,coeff_comp_linear,coeff_derivative]

lemma divisor_bound [Nontrivial R] (P : UnitsAt R) (sw : rowsOf p W) (cw : W.card=n+2) :
    (divisor P.up X W).natDegree≤n+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [divisor_coeff P sw,coeff_eq_zero_of_natDegree_lt (by rw [full_degree,cw]; omega),
    zero_mul,zero_mul]

lemma divisor_top [Nontrivial R] (P : UnitsAt R) (sw : rowsOf p W) (cw : W.card=n+2) :
    (divisor P.up X W).coeff (n+1) = ((n: R)+2)*(-(p:R))^(n+1) := by
  have he := (product_monic (W.map (form (ratios P)))).coeff_natDegree
  change (full (ratios P) W).coeff (full (ratios P) W).natDegree=1 at he
  rw [full_degree,cw] at he
  rw [divisor_coeff P sw,he,one_mul,Nat.cast_succ]
  ring

lemma divisor_top_ne [IsDomain R] [CharZero R] (p n : ℕ) (hp : 0<p) :
    ((n:R)+2)*(-(p:R))^(n+1)≠0 := by
  have h : (n:R)+2≠0 := by
    exact_mod_cast (show n+2≠0 by omega)
  exact mul_ne_zero h (pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne')))

lemma divisor_div [IsDomain R] [CharZero R] (P : UnitsAt R) (sw : rowsOf p W)
    (su : rowsOf p U) (hp : 0<p) (eq : divisor P.up X W=divisor P.up X U) :
    (full (ratios P) W).divX=(full (ratios P) U).divX := by
  ext i
  have he := congrArg (fun Q : R[X] => Q.coeff i) eq
  rw [divisor_coeff P sw,divisor_coeff P su] at he
  rw [coeff_divX,coeff_divX]
  have hn : (i:R)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero i)
  exact mul_right_cancel₀ hn (mul_right_cancel₀ (pow_ne_zero _
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne'))) he)

end D7.RowRec
