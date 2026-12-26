import D7.StateResponse

/-!
# Switching the selection of the parent within a type group

For a group of degree p choose L divisible by p. Replacing Y by
Y(1+T)^(L/p) implements the shift of the parent weight. This map
fixes T and reduces to the identity modulo T, so the first unequal
coefficient of a pair of products is unchanged.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def twistBase (k : ℕ) : Uni →+* Bi := eval₂RingHom (C.comp C) (C X * (1+X)^k)
def twist (k : ℕ) : Bi →+* Bi := eval₂RingHom (twistBase k) X

lemma lift_X : liftT X = X := map_X _
lemma lift_C (a : ℚ) : liftT (C a) = C (C a) := map_C _
lemma twist_X (k : ℕ) : twist k X = X := eval₂_X _ _
lemma twist_C (k : ℕ) (p : Uni) : twist k (C p) = twistBase k p := eval₂_C _ _
lemma twistBase_X (k : ℕ) : twistBase k X = C X * (1+X)^k := eval₂_X _ _
lemma twistBase_C (k : ℕ) (a : ℚ) : twistBase k (C a) = C (C a) := eval₂_C _ _

lemma twist_lift (k : ℕ) (p : Uni) : twist k (liftT p) = liftT p := by
  have e : (twist k).comp liftT = liftT :=
    ringHom_ext' (RingHom.ext_rat _ _) (by rw [RingHom.comp_apply,lift_X,twist_X])
  exact DFunLike.congr_fun e p

lemma twist_zero (k : ℕ) (p : Bi) : eval 0 (twist k p) = eval 0 p := by
  have e : (evalRingHom 0).comp (twistBase k) = RingHom.id Uni := by
    apply ringHom_ext' (RingHom.ext_rat _ _)
    rw [RingHom.comp_apply,twistBase_X]
    change eval 0 _ = X
    simp [eval_mul,eval_pow]
  have h : (evalRingHom 0).comp (twist k) = evalRingHom 0 := by
    apply ringHom_ext
    · intro q
      rw [RingHom.comp_apply,twist_C]
      exact (DFunLike.congr_fun e q).trans eval_C.symm
    rw [RingHom.comp_apply,twist_X]
  exact DFunLike.congr_fun h p

lemma twist_step (k : ℕ) {p : Bi} {n : ℕ} (hp : X^n ∣ p) :
    X^(n+1) ∣ twist k p - p := by
  obtain ⟨w,rfl⟩ := hp
  rw [_root_.map_mul,_root_.map_pow,twist_X,←mul_sub,pow_succ]
  apply mul_dvd_mul_left
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,twist_zero,sub_self]

lemma twist_term {j : Tag} {k L : ℕ} (h : k*j.2.card=L) :
    twist k (response L false j) = response L true j := by
  rw [response,response,_root_.map_add,_root_.map_one,_root_.map_mul,twist_C,twist_lift,
    _root_.map_pow,twistBase_X,mul_pow,←pow_mul,h,amplitude,amplitude]
  simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,_root_.map_mul,_root_.map_pow,
    _root_.map_add,_root_.map_one,lift_X,mul_assoc]

lemma twist_group (l : Multiset Tag) {k L : ℕ} (h : ∀ j ∈ l, k*j.2.card=L) :
    twist k (responseProd L false l) = responseProd L true l := by
  rw [responseProd,responseProd,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj => twist_term (h j hj))

end D7.State

