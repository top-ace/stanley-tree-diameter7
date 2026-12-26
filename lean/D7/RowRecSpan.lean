import D7.RowRecMinimal
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank is the dimension of the span of the combined functions

Here functions of z are kept as functions, so the statement includes
arbitrary linear projections. The left inverse of the restriction to
occupied positions realizes every individual coordinate in that span.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def point (F G : Directions) (z : Vector) : projections F G :=
  ⟨(F z,G z),Submodule.subset_span ⟨z,rfl⟩⟩

def realize (F G : Directions) :
    Module.Dual ℚ (projections F G) →ₗ[ℚ] (Vector → ℚ) where
  toFun φ := fun z => φ (point F G z)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coordLeft (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) where
  toFun w := w.val.1 p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def coordRight (F G : Directions) (p : ℕ) : Module.Dual ℚ (projections F G) where
  toFun w := w.val.2 p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def vectorSpan (F : Directions) :=
  Submodule.span ℚ (Set.range (fun p => fun z => F z p))

lemma realize_inj (F G : Directions) : Function.Injective (realize F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro φ hφ
  apply LinearMap.ext
  intro w
  change φ w=0
  obtain ⟨v,hv⟩ := w
  apply Submodule.span_induction (R:=ℚ) (p:=fun v h => φ ⟨v,h⟩=0) _ _ _ _ hv
  · rintro _ ⟨z,rfl⟩
    exact congrFun hφ z
  · exact map_zero φ
  · intro x y hx hy a b
    exact (map_add φ (⟨x,hx⟩ : projections F G) ⟨y,hy⟩).trans
      (by rw [a,b,zero_add])
  · intro a x hx hh
    exact (map_smul φ a (⟨x,hx⟩ : projections F G)).trans (by rw [hh,smul_zero])

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

theorem Family.range_eq (e : Family L M h F G) :
    LinearMap.range (realize F G) = vectorSpan (F+G) := by
  apply le_antisymm
  · rintro _ ⟨φ,rfl⟩
    let S := moving (L+M) (F+G)
    let E := combinedMap S F G
    obtain ⟨D,hD⟩ := LinearMap.exists_leftInverse_of_injective E
      (LinearMap.ker_eq_bot.mpr e.injective_combined)
    let b := Pi.basisFun ℚ (Fin S.card)
    have he : realize F G φ =
        ∑ i, φ (D (b i)) • (fun z => (F+G) z (S.equivFin.symm i).val) := by
      funext z
      have he := congrArg (fun w => φ (D w)) (b.sum_repr (E (point F G z)))
      have hid : D (E (point F G z))=point F G z :=
        DFunLike.congr_fun hD (point F G z)
      rw [hid] at he
      simp only [map_sum,map_smul,Pi.basisFun_repr,b] at he
      rw [Finset.sum_apply]
      change φ (point F G z) = _
      rw [←he]
      apply Finset.sum_congr rfl
      intro i _
      change (F+G) z (S.equivFin.symm i).val * φ (D (b i)) = _
      exact mul_comm _ _
    rw [he]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(S.equivFin.symm i).val,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact ⟨coordLeft F G p+coordRight F G p,rfl⟩

theorem Family.span_entries (e : Family L M h F G) (p : ℕ) :
    (fun z => F z p) ∈ vectorSpan (F+G) ∧ (fun z => G z p) ∈ vectorSpan (F+G) := by
  rw [←e.range_eq]
  exact ⟨⟨coordLeft F G p,rfl⟩,⟨coordRight F G p,rfl⟩⟩

theorem Family.rank_eq (e : Family L M h F G) :
    Module.finrank ℚ (vectorSpan (F+G))=rho F G := by
  rw [←e.range_eq,LinearMap.finrank_range_of_inj (realize_inj F G),Subspace.dual_finrank_eq]
  rfl

lemma Family.rank_one_at (e : Family L M h F G) (one : rho F G=1) {p : ℕ}
    (hp : p∈moving (L+M) (F+G)) {z : Vector} (hz : (F+G) z p=0) :
    F z=0 ∧ G z=0 := by
  let _ := Module.Finite.of_injective _ e.injective_combined
  let φ := coordLeft F G p+coordRight F G p
  have inj : Function.Injective φ := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (one.trans (Module.finrank_self ℚ).symm)).mpr
    obtain ⟨_,w,hw⟩ := moving_mem.mp hp
    have hn : φ (point F G w)≠0 := hw
    intro a
    exact ⟨(a / φ (point F G w)) • point F G w, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]⟩
  have he : point F G z=0 := inj (show φ (point F G z)=φ 0 by rw [map_zero]; exact hz)
  exact Prod.mk.inj (show (F z,G z)=(0,0) from congrArg Subtype.val he)

lemma Family.one_active (e : Family L M h F G) {p : ℕ}
    (single : moving L F={p}) : rho F G=1 := by
  have inj : Function.Injective (coordLeft F G p) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hz : w.val.1=0 := by
      funext q
      by_cases hq : q=p
      · subst q; exact hw
      · exact (e.projected_support w q).1 (by rw [single]; simpa using hq)
    have h₀ : (column L h w.val.1).divX=0 := by simp [hz,column]
    have hg := (Relation.left_zero e.sizes (e.projected w) h₀).2
    exact Subtype.ext (Prod.ext hz hg)
  exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective inj).trans
    (Module.finrank_self ℚ).le) e.rank_pos

end D7.RowRec
