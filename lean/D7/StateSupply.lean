import D7.StateGrid

/-!
# Outside weights of the single-side response

At T=0 and Y=3 all zero-child and terminal factors are strictly
positive. This verifies the only noncancellation condition used
by the coefficient comparison.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def supply₀ (L : ℕ) (s t : Side) :=
  (gridLeft L s + gridX*gridRight L s) * gridLeft L t
def supply₁ (L : ℕ) (s t : Side) :=
  gridX * (gridLeft L s + gridV L * gridRight L s) * gridRight L t

def checkpoint : Bi →+* ℚ := (evalRingHom 3).comp (evalRingHom 0)

lemma checkpoint_const (a : ℚ) : checkpoint (constBi a) = a := by
  change eval 3 (eval 0 (C (C a))) = a
  rw [eval_C,eval_C]

lemma checkpoint_x : checkpoint gridX = 2 := checkpoint_const _
lemma checkpoint_z : checkpoint gridZ = 3 := checkpoint_const _
lemma checkpoint_y : checkpoint gridY = 3 := by
  change eval 3 (eval 0 (C X)) = 3
  rw [eval_C,eval_X]

lemma checkpoint_v (L : ℕ) : checkpoint (gridV L) = 2 := by
  change eval 3 (eval 0 (liftT (stretchV L))) = 2
  rw [lift_zero,eval_C,stretchV]
  simp [eval_mul,eval_pow]

lemma checkpoint_g (L : ℕ) : checkpoint (gridG L) = 0 := by
  rw [gridG,_root_.map_mul,_root_.map_sub,_root_.map_mul,_root_.map_mul,
    _root_.map_add,_root_.map_add,_root_.map_one,checkpoint_x,checkpoint_y,
    checkpoint_z,checkpoint_v]
  ring

lemma terminal_checkpoint {x : Bi} (hx : checkpoint x = 2) (c : Row) :
    checkpoint (terminalProd x gridZ c) = terminalUnit c := by
  simp only [terminalProd,terminalUnit,map_multiset_prod,Multiset.map_map,Function.comp_def,
    _root_.map_add,_root_.map_one,_root_.map_mul,_root_.map_pow,hx,checkpoint_z]

lemma dark_checkpoint (L : ℕ) {k : Bi} (hk : 0 < checkpoint k) {w : Bi}
    (hw : checkpoint w = 2) (s : Side) :
    0 < checkpoint ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) k w)).prod := by
  rw [map_multiset_prod,Multiset.map_map]
  apply rational_prod_pos
  intro c _
  simp only [Function.comp_def,darkTerm,_root_.map_add,_root_.map_mul,_root_.map_pow,
    terminal_checkpoint checkpoint_x,terminal_checkpoint (checkpoint_v L),checkpoint_g,
    hw,checkpoint_y,zero_mul,add_zero]
  have := unit_positive c
  positivity

lemma checkpoint_left (L : ℕ) (s : Side) : 0 < checkpoint (gridLeft L s) := by
  rw [gridLeft,_root_.map_mul,terminal_checkpoint checkpoint_x]
  exact mul_pos (unit_positive _) (dark_checkpoint _ (by simp) checkpoint_x s)

lemma checkpoint_right (L : ℕ) (s : Side) : 0 < checkpoint (gridRight L s) := by
  rw [gridRight,_root_.map_mul,_root_.map_mul,_root_.map_mul,
    terminal_checkpoint (checkpoint_v L),_root_.map_pow,_root_.map_pow,checkpoint_y,checkpoint_z]
  exact mul_pos (mul_pos (by positivity) (unit_positive _))
    (dark_checkpoint _ (by rw [checkpoint_y]; norm_num) (checkpoint_v L) s)

lemma supplies_nonzero (L : ℕ) (s t : Side) :
    eval 0 (supply₀ L s t + supply₁ L s t) ≠ 0 := by
  have h : 0 < checkpoint (supply₀ L s t + supply₁ L s t) := by
    simp only [supply₀,supply₁,_root_.map_add,_root_.map_mul,checkpoint_x,checkpoint_v]
    have := checkpoint_left L s
    have := checkpoint_right L s
    have := checkpoint_left L t
    have := checkpoint_right L t
    positivity
  intro e
  change 0 < eval 3 (eval 0 _) at h
  rw [e,eval_zero] at h
  exact (lt_irrefl _ h)

theorem single_formula (L : ℕ) {s t : Side} (h : bothLit s t) (hs : positive s = 0) :
    scaledCore (n:=2) gridX (gridV L) gridY gridZ (gridG L) s t =
    gridY * (constBi (branchUnit (positive t)) *
      mixResponse L (supply₀ L s t) (supply₁ L s t) (positive t)) := by
  obtain ⟨l,r⟩ := grid_open L s
  obtain ⟨a,b⟩ := grid_open L t
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,l,r,a,b,hs,mixResponse,supply₀,supply₁]
  simp only [branchUnit,responseProd,Multiset.map_zero,Multiset.prod_zero,_root_.map_one]
  ring

end D7.State

