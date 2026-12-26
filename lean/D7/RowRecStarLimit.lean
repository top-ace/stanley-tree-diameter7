import D7.RowRecStarInvert

/-!
# Independence of the spoke coefficients over the label polynomials

At Z=infinity the tilt becomes -1. The unselected and selected
products then have the same zero-child factors. Every coefficient
has the same nonzero multiplier times the ordinary endpoint share.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths zeroRows degree)
open D7.Zero (LabelField JointField formalZ varY constY labelZ phi psi plain chosen offFactor
  onFactor varY_ne)

lemma independent_limit {S : Finset ℕ} {b : LabelField} (hb : b≠0)
    (hp : ∀ p ∈ S, 0<p) (f : ℕ → JointField)
    (hf : ∀ p ∈ S, AtValue 0 (f p) (b*psi formalZ p))
    (g : ℕ → Poly) (eq : ∑ p ∈ S, f p*reLabel (g p)=0) :
    ∀ p ∈ S, g p=0 := by
  intro p hm
  by_contra ne
  let T := S.filter (fun i => g i≠0)
  have ht : T.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hm,ne⟩⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image T (fun j => (g j).natDegree) ht
  obtain ⟨mem,nz⟩ := Finset.mem_filter.mp hk
  let n := (g k).natDegree
  have lim (j : ℕ) (hj : j∈S) : (g j).natDegree≤n := by
    by_cases z : g j=0
    · rw [z,Polynomial.natDegree_zero];exact Nat.zero_le _
    exact hmax j (Finset.mem_filter.mpr ⟨hj,z⟩)
  have r := at_fin_sum S (fun j => f j*(varY LabelField^n*reLabel (g j)))
    (fun j => b*psi formalZ j*constY ((g j).coeff n))
    (fun j hj => (hf j hj).mul (scaled_label (g j) (lim j hj)))
  have w : ∑ j ∈ S, f j*(varY LabelField^n*reLabel (g j))=0 := by
    simp_rw [mul_left_comm (f _) (varY LabelField^n)]
    rw [←Finset.mul_sum,eq,mul_zero]
  rw [w] at r
  have d := r.unique (at_zero _)
  simp_rw [mul_assoc b] at d
  rw [←Finset.mul_sum] at d
  exact (Polynomial.leadingCoeff_ne_zero.mpr nz)
    (psi_independent (fun j => (g j).coeff n) hp ((mul_eq_zero.mp d).resolve_left hb) k mem)

def lastTilt := (varY LabelField*labelZ-1)/(1-varY LabelField)

lemma last_rule : labelZ + lastTilt = (varY LabelField)⁻¹*(1+lastTilt) := by
  have h := varY_ne LabelField
  have d := sub_ne_zero.mpr (D7.Zero.varY_ne_one LabelField).symm
  unfold lastTilt
  field_simp
  ring

lemma last_at : AtValue 0 lastTilt (-1) := by
  simpa only [zero_mul,zero_sub,sub_zero,div_one,lastTilt,labelZ] using
    (((at_var 0).mul (at_literal _ formalZ)).sub (at_one _)).div
      ((at_one _).sub (at_var _)) (by simp)

lemma last_off (p : ℕ) :
    AtValue 0 (offFactor labelZ lastTilt p) (onFactor formalZ p) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,offFactor,onFactor,labelZ] using
    (at_one _).add (last_at.mul ((at_literal _ formalZ).pow p))

lemma last_regular : D7.Zero.RegularShares labelZ lastTilt := by
  intro p hp
  have nz := sub_ne_zero.mpr (formal_powers p hp).symm
  exact ⟨(last_off p).nonzero nz,
    ((at_one 0).sub ((at_literal _ formalZ).pow p)).nonzero nz⟩

def spokeTest {K : Type} [Field K] (y a : K) (s : Trunk.Side) (p : ℕ) :=
  plain y a s * phi y a p + (a*chosen y s)*psi y p

lemma last_spoke (s : Trunk.Side) {p : ℕ} (hp : 0<p) :
    AtValue 0 (spokeTest labelZ lastTilt s p)
      ((plain formalZ (-1) s - chosen formalZ s)*psi formalZ p) := by
  have nz := sub_ne_zero.mpr (formal_powers p hp).symm
  have y := at_literal 0 formalZ
  have f := (last_at.mul (y.pow p)).div (last_off p) nz
  rw [neg_one_mul] at f
  have h := ((y.plain_at last_at s).mul f).add
    ((last_at.mul (y.chosen_at s)).mul ((y.pow p).neg.div ((at_one _).sub (y.pow p)) nz))
  rw [sub_mul,sub_eq_add_neg]
  rw [neg_one_mul,neg_mul] at h
  exact h

lemma last_multiplier (s : Trunk.Side) (hd : 0<degree s) :
    plain formalZ (-1) s-chosen formalZ s≠0 := by
  have f : offFactor formalZ (-1)=onFactor formalZ := by
    funext p;rw [offFactor,neg_one_mul,←sub_eq_add_neg,onFactor]
  have nz : ((widths s).map (onFactor formalZ)).prod≠0 := by
    rw [Ne,Multiset.prod_eq_zero_iff]
    intro h
    obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
    exact (sub_ne_zero.mpr (formal_powers _ (Trunk.widths_positive s _ hp)).symm) e
  rw [plain,chosen,D7.Zero.offWeight,D7.Zero.onWeight,f,←one_sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr (formal_powers _ hd).symm) nz

end D7.RowRec
