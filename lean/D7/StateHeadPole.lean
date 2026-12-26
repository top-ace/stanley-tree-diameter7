import D7.StateUnmixed

/-!
# Switching off the ordinary factor of the quiet side

At x=0 choose y=2 and g=-2^(-p) for the greatest zero-child size p.
The ordinary message of this side vanishes and its selected message
is strictly positive. Its neighbour can therefore be identified by
the coefficient linear in x.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma terminal_null {K : Type} [CommRing K] (z : K) (c : Row) :
    terminalProd 0 z c = 1 := by simp [terminalProd,Multiset.map_const']

lemma star_null {K : Type} [CommRing K] (y z : K) (c : Row) :
    starProd 0 y z c = y^c.card := by simp [starProd,Multiset.map_const']

lemma left_null (v y z g : ℚ) (s : Side) :
    leftState 0 v y z g s = ((widths s).map fun p => 1+g*y^p).prod := by
  unfold leftState ordinaryTerm litTerm darkTerm
  simp [terminal_null,star_null,widths,Multiset.map_map,Multiset.map_const']

lemma right_quiet (v y z g : ℚ) {s : Side} (hs : positive s=0) :
    rightState 0 v y z g s =
      y^effective s*z^Trunk.leaves s * (terminalProd v z (direct s) *
        ((zeroRows s).map fun c => y*(1+v*y^c.card*terminalProd v z c)+g*y^c.card).prod) := by
  unfold rightState ordinaryTerm darkTerm
  simp [hs,terminal_null,star_null]

lemma head_zero_witness {s : Side} (hs : zeroRows s ≠ 0) (hq : positive s=0) :
    ∃ g : ℚ, 0 < 1+g ∧ ∀ v z : ℚ, 0 < v → 0 < z →
      leftState 0 v 2 z g s = 0 ∧ rightState 0 v 2 z g s ≠ 0 := by
  have hn : widths s ≠ 0 := by simp [widths,hs]
  obtain ⟨p,hp,hmax⟩ := Multiset.exists_max_image id hn
  have hl : 1 < (2:ℚ)^p := one_lt_pow₀ (by norm_num) (widths_positive s p hp).ne'
  have hh : 0 < (2:ℚ)^p := zero_lt_one.trans hl
  refine ⟨-((2:ℚ)^p)⁻¹,?_,fun v z hv hz => ?_⟩
  · linarith [(inv_lt_one₀ hh).mpr hl]
  rw [left_null,right_quiet _ _ _ _ hq]
  constructor
  · apply Multiset.prod_eq_zero_iff.mpr
    exact Multiset.mem_map.mpr ⟨p,hp,by rw [neg_mul,inv_mul_cancel₀ hh.ne',add_neg_cancel]⟩
  have ht : 0 < terminalProd v z (direct s) := rational_prod_pos _ _ (by intros; positivity)
  refine (mul_pos (by positivity) (mul_pos ht (rational_prod_pos _ _ ?_))).ne'
  intro c hc
  have hi : c.card ∈ widths s := Multiset.mem_map.mpr ⟨c,hc,rfl⟩
  have he : (2:ℚ)^c.card ≤ 2^p := pow_le_pow_right₀ (by norm_num) (hmax _ hi)
  have hv' : 0 < terminalProd v z c := rational_prod_pos _ _ (by intros; positivity)
  have hp' : 0 < v*2^c.card*terminalProd v z c := by positivity
  rw [neg_mul,←div_eq_inv_mul]
  linarith [(div_le_one hh).mpr he]

def xG (z g : ℚ) := C g - C (z/(z-1))*X

lemma transverse_rule {z g v : ℚ} (hz : 1 < z) (h : 2*(1+v)+g = z*(1+g)) :
    C 2*(1+C v) + xG z g = C z * (1+X+xG z g) := by
  have e := congrArg (C : ℚ →+* Uni) h
  have f := congrArg (C : ℚ →+* Uni) (div_mul_cancel₀ z (sub_ne_zero.mpr hz.ne'))
  simp only [_root_.map_add,_root_.map_mul,_root_.map_sub,_root_.map_one] at e f
  rw [xG]
  linear_combination e + X*f

lemma left_special (v z g : ℚ) (s : Side) :
    eval 0 (leftState X (C v) (C 2) (C z) (xG z g) s) = leftState 0 v 2 z g s := by
  unfold leftState ordinaryTerm litTerm darkTerm terminalProd starProd xG
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma right_special (v z g : ℚ) (s : Side) :
    eval 0 (rightState X (C v) (C 2) (C z) (xG z g) s) = rightState 0 v 2 z g s := by
  unfold rightState ordinaryTerm litTerm darkTerm terminalProd starProd xG
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

end D7.State

