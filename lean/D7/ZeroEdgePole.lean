import D7.ZeroEdgeTable

/-!
# A separating pole for the largest remaining degree

Work over the algebraic closure of the coefficient field. If the
target is (p,h), take t^p = z, a primitive p-th root ξ, and evaluate
at ξ/t^h. The same point works for h = 0. Raising a competing equation
to the p-th power fixes the ratio of exponents; primitivity then forces
equality of degrees. There is no use of analytic continuation.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

variable {F : Type} [Field F] (z : F)

def typePower (k : Kind) : Polynomial F := X^k.1 * C (z^k.2)

def typePole (k : Kind) := typePower z k - 1

lemma type_constant {k : Kind} (hk : 0 < k.1) :
    eval 0 (typePower z k) = 0 := by simp [typePower,zero_pow hk.ne']

lemma type_den_ne {k : Kind} (hk : 0 < k.1) : typePole z k ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  rw [typePole,eval_sub,type_constant z hk,eval_one,eval_zero] at e
  exact neg_ne_zero.mpr one_ne_zero (by simpa only [zero_sub] using e)

lemma edge_weight_form (k : Kind) :
    edgeWeight (varY F) (constY z) k = embedY F (typePower z k) := by
  simp only [edgeWeight,typePower,varY,constY,map_mul,map_pow]

lemma edge_regular_form (h : Function.Injective (fun i : ℕ => z^i)) :
    regularEdge (varY F) (constY z) := by
  intro i j he
  change edgeWeight (varY F) (constY z) (i,j) ≠ 1
  rw [edge_weight_form,←map_one (embedY F)]
  apply (embedY_inj F).ne
  intro f
  by_cases hi : i=0
  · subst i
    have g : z^j = z^0 := by
      have a := congrArg (eval 0) f
      simpa [typePower] using a
    have := h g
    omega
  have a := congrArg (eval 0) f
  rw [type_constant z (by exact Nat.pos_of_ne_zero hi),eval_one] at a
  exact zero_ne_one a

lemma variable_constant_ne : varY F ≠ constY z := by
  apply (embedY_inj F).ne
  intro h
  have e := congrArg natDegree h
  rw [natDegree_X,natDegree_C] at e
  exact one_ne_zero e

lemma independent_powers (F : Type) [Field F] :
    Function.Injective (fun i : ℕ => (varY F)^i) := by
  intro i j h
  simp only [varY,←map_pow] at h
  have e := congrArg natDegree (embedY_inj F h)
  rwa [natDegree_X_pow,natDegree_X_pow] at e

abbrev poleEval (p : AlgebraicClosure F) : Polynomial F →+* AlgebraicClosure F :=
  eval₂RingHom (algebraMap F _) p

lemma pole_power (p : AlgebraicClosure F) (k : Kind) :
    poleEval p (typePower z k) = p^k.1 * algebraMap F _ z ^ k.2 := by
  have h : poleEval p X = p := eval₂_X _ _
  rw [typePower,_root_.map_mul,_root_.map_pow,h,
    show poleEval p (C (z^k.2)) = algebraMap F _ (z^k.2) from eval₂_C _ _,_root_.map_pow]

variable [CharZero F]

lemma separating_pole {k : Kind} (hk : 0 < k.1) (hz : z ≠ 0) :
    ∃ a : AlgebraicClosure F, poleEval a (typePower z k) = 1 ∧
      ∀ j : Kind, 0 < j.1 → j.1 ≤ k.1 →
        (Function.Injective (fun i : ℕ => z^i) ∨ (k.2 = 0 ∧ j.2 = 0)) →
        poleEval a (typePower z j) = 1 → j=k := by
  let : NeZero k.1 := ⟨hk.ne'⟩
  let ι := algebraMap F (AlgebraicClosure F)
  have hι : Function.Injective ι := ι.injective
  have hn : ι z ≠ 0 := by rw [←map_zero ι];exact hι.ne hz
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (ι z) hk
  have ht0 : t ≠ 0 := by
    intro h
    rw [h,zero_pow hk.ne'] at ht
    exact hn ht.symm
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) k.1
  have coeff (j : Kind) :
      poleEval (ξ/t^k.2) (typePower z j) = 1 ↔
        ξ^j.1 * (ι z)^j.2 = t^(k.2*j.1) := by
    rw [pole_power,div_pow,div_mul_eq_mul_div,div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ ht0)),
      ←pow_mul]
  refine ⟨ξ/t^k.2,?_,?_⟩
  · rw [coeff,hξ.pow_eq_one,one_mul,mul_comm k.2,pow_mul,ht]
  intro j hj hle sep he
  rw [coeff] at he
  have same : k.1*j.2=k.2*j.1 := by
    rcases sep with inj|⟨a,b⟩
    · have d := congrArg (fun x => x^k.1) he
      simp only [mul_pow,←pow_mul] at d
      rw [mul_comm j.1,pow_mul,hξ.pow_eq_one,one_pow,one_mul,
        mul_comm j.2,mul_comm (k.2*j.1),pow_mul t,ht,←map_pow,←map_pow] at d
      exact inj (hι d)
    rw [a,b,mul_zero,zero_mul]
  rw [←same,pow_mul,ht] at he
  have h1 := mul_right_cancel₀ (pow_ne_zero _ hn) (he.trans (one_mul _).symm)
  have eq : j.1=k.1 := hle.eq_or_lt.resolve_right (fun h => hξ.pow_ne_one_of_pos_of_lt hj.ne' h h1)
  rw [eq,mul_comm k.2] at same
  exact Prod.ext eq (Nat.eq_of_mul_eq_mul_left hk same)

end D7.Zero
