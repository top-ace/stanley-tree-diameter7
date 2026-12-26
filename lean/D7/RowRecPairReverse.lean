import D7.RowRecPairShape

/-!
# Passing to the reversed variable for two equal multiplicities

The substitutions are made at nonzero rational points. The resulting
polynomial identity holds everywhere by infinitude.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma reverse_line (x t : ℚ) (ht : t≠0) :
    eval t (Reversed.line x)=t*eval t⁻¹ (Low.lin x) := by
  simp [Reversed.line,Low.lin,eval_mul,ht,mul_add]
  exact mul_comm _ _

lemma reverse_first (x y z t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.U x y z l) =
      t^(l+1)*eval t⁻¹ (firstPair x y z l - C (x*y^l+z*y*x^l)) := by
  simp only [Reversed.U,firstPair,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    reverse_line _ _ ht,mul_pow,pow_succ]
  ring

lemma reverse_second (x y z t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.V x y z l) =
      t^l*eval t⁻¹ (secondPair x y z l - C (z*y^l-x^l)) := by
  simp only [Reversed.V,secondPair,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    reverse_line _ _ ht,mul_pow]
  ring

lemma reverse_size (x y t : ℚ) (l : ℕ) (ht : t≠0) :
    eval t (Reversed.line x^l*Reversed.line y^l-C ((x*y)^l)*X^(2*l)) =
      t^(2*l)*eval t⁻¹ (Low.lin x^l*Low.lin y^l-C ((x*y)^l)) := by
  simp only [eval_sub,eval_mul,eval_pow,eval_X,eval_C,reverse_line _ _ ht,mul_pow,
    two_mul,pow_add]
  ring

lemma reverse_pair {x y z : ℚ} {l : ℕ} (h : pairEquation x y z l) :
    Reversed.rem x y z l = 0 := by
  apply eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0:ℚ)).infinite_compl.mono
  intro t ht
  change t≠0 at ht
  change eval t (Reversed.rem _ _ _ _) = eval t 0
  rw [Reversed.rem,eval_sub,eval_mul,reverse_first _ _ _ _ _ ht,
    reverse_second _ _ _ _ _ ht,eval_mul,eval_C,reverse_size _ _ _ _ ht,
    eval_zero,mul_mul_mul_comm,←pow_add,show l+1+l=2*l+1 by omega,pow_succ,
    ←eval_mul]
  unfold pairEquation at h
  rw [←h,eval_mul,eval_mul,eval_C,eval_X]
  field_simp
  ring

theorem Obstruction.not_pair {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}
    (e : Obstruction L j l f g c T) : ¬PairShape L j l c := by
  rintro ⟨x,y,hxy,ha,hs,hx,hy,hl⟩
  obtain ⟨z,hz,eq⟩ := e.pair_equation hxy ha hs hx hy hl
  have px := e.positive x (Multiset.mem_toFinset.mp (by rw [hs]; simp))
  have py := e.positive y (Multiset.mem_toFinset.mp (by rw [hs]; simp))
  exact Reversed.exclude (x:ℚ) (y:ℚ) z l e.at_least_two
    (Nat.cast_ne_zero.mpr px.ne') (Nat.cast_ne_zero.mpr py.ne')
    (Nat.cast_injective.ne hxy) hz (reverse_pair eq)

end D7.RowRec
