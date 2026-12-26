import D7.StateUnmarked

/-!
# Reading ordinary type multiplicities

Move x transversely to a prescribed zero of its ordinary factor.
The prescribed factors contribute exactly one power of X each, and
the remaining polynomial has nonzero constant coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (u y z a : ℚ)

def sampleX : Uni := C (-u) + X
def sampleG : Uni := C (-a) + C ((y-z)/(z-1))*X

lemma sample_rule (h : Test u y z a) (he : y*(1+ -u) + -a = z*(1+ -u + -a)) :
    C y * (1+sampleX u) + sampleG y z a = C z * (1+sampleX u+sampleG y z a) := by
  have hn : z-1 ≠ 0 := sub_ne_zero.mpr h.zsmall.ne
  have hc := congrArg (C : ℚ →+* Uni) he
  have hh := congrArg (C : ℚ →+* Uni) (div_mul_cancel₀ (y-z) hn)
  simp only [map_mul,map_add,map_sub,map_one] at hc hh
  unfold sampleX sampleG
  linear_combination hc - X*hh

lemma sample_rest (s : Side) :
    eval 0 (restValue (sampleX u) (C y) (C z) (sampleG y z a) s) =
      restValue (-u) y z (-a) s := by
  unfold restValue litTerminals headValue darkTerm terminalProd starProd
  split <;> simp [sampleX,sampleG,eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma sample_nonzero (h : Test u y z a) (s : Side) {R : ℚ} (hr : 2^(zeroRows s).card < R)
    (he : ∀ i j, 1 ≤ contrast u y z i j ∨ contrast u y z i j * R ≤ 1) :
    eval 0 (restValue (sampleX u) (C y) (C z) (sampleG y z a) s) ≠ 0 := by
  rw [sample_rest,restValue,litTerminals]
  refine mul_ne_zero (mul_ne_zero (h.terminal_pos _).ne'
    (rational_prod_pos _ _ (fun _ _ => h.terminal_pos _)).ne') ?_
  split
  · exact one_ne_zero
  exact h.head_ne (by assumption) hr he

def sampleProduct (l : Multiset Kind) := typeProduct (sampleX u) (C y) (C z) l

lemma sample_factor {p q : Kind}
    (h : 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) (hy : 0 < y) (hz : 0 < z) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧
      typeFactor (sampleX u) (C y) (C z) q = X^(if p=q then 1 else 0) * f := by
  by_cases e : p=q
  · refine ⟨C (y^q.1*z^q.2),by rw [eval_C]; positivity,?_⟩
    have he := congrArg (C : ℚ →+* Uni) (h.mpr e.symm)
    simp only [map_add,map_one,map_mul,map_pow,map_zero] at he
    rw [typeFactor,sampleX,ite_eq_left e,pow_one,map_mul,map_pow,map_pow]
    linear_combination he
  refine ⟨typeFactor (sampleX u) (C y) (C z) q,?_,by rw [ite_eq_right e,pow_zero,one_mul]⟩
  simpa only [typeFactor,sampleX,eval_add,eval_mul,eval_pow,eval_one,eval_C,eval_X,add_zero]
    using (mt h.mp (Ne.symm e))

lemma sample_product (l : Multiset Kind) (p : Kind)
    (h : ∀ q ∈ l, 1 + -u*y^q.1*z^q.2 = 0 ↔ q=p) (hy : 0 < y) (hz : 0 < z) :
    ∃ f : Uni, eval 0 f ≠ 0 ∧ sampleProduct u y z l = X^(l.count p) * f := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨1,by simp,by simp [sampleProduct,typeProduct]⟩
  | cons q l ih =>
    obtain ⟨f,hf,ef⟩ := sample_factor u y z (h q (Multiset.mem_cons_self _ _)) hy hz
    obtain ⟨g,hg,eg⟩ := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    refine ⟨f*g,by rw [eval_mul]; exact mul_ne_zero hf hg,?_⟩
    rw [sampleProduct,typeProduct,Multiset.map_cons,Multiset.prod_cons,ef,←typeProduct,
      ←sampleProduct,eg,Multiset.count_cons,pow_add]
    ring

end D7.State

