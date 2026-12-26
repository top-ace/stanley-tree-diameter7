import D7.RowRecSpace

/-!
# Both dimension budgets on actual direction arrays

The combined coordinates give one injective map. The trimmed numerator
gives a second one. Their injectivity is a consequence of the unequal
profiles and the first-order comparison, not a rank hypothesis.
-/

noncomputable section
open Polynomial
open scoped Classical
namespace D7.RowRec

def combinedMap (S : Finset ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] (Fin S.card → ℚ) where
  toFun w := fun i => (w.val.1+w.val.2) (S.equivFin.symm i).val
  map_add' := by
    intro v w
    funext i
    simp
    ring
  map_smul' := by
    intro a v
    funext i
    simp [mul_add]

def numeratorMap (L : Multiset ℕ) (h : ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] Poly where
  toFun w := (column L h w.val.1).divX
  map_add' := by intros; simp [column_add,divX_add]
  map_smul' := by intros; simp [column_smul,divX_C_mul,smul_eq_C_mul]

def offsetMap (M : Multiset ℕ) (h : ℕ) (F G : Directions) :
    (projections F G) →ₗ[ℚ] ℚ where
  toFun w := offset M h w.val.2
  map_add' := by intros; simp [offset,column_add,add_div]
  map_smul' := by intros; simp [offset,column_smul,eval_mul,mul_div_assoc]

variable {L M : Multiset ℕ} {h : ℕ} {F G : Directions}

lemma Family.injective_combined (e : Family L M h F G) :
    Function.Injective (combinedMap (moving (L+M) (F+G)) F G) := by
  let S := moving (L+M) (F+G)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have hz : w.val.1+w.val.2=0 := by
    funext p
    by_cases hp : p ∈ S
    · obtain ⟨i,hi⟩ := S.equivFin.symm.surjective ⟨p,hp⟩
      have he := congrFun hw i
      change (w.val.1+w.val.2) (S.equivFin.symm i).val=0 at he
      rw [hi] at he
      exact he
    · exact (e.projected_support w p).2.2 hp
  obtain ⟨hf,hg⟩ := Relation.separate e.sizes (e.projected w) hz
  exact Subtype.ext (Prod.ext hf hg)

lemma Family.injective_numerator (e : Family L M h F G) :
    Function.Injective (numeratorMap L h F G) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  obtain ⟨hf,hg⟩ := Relation.left_zero e.sizes (e.projected w) hw
  exact Subtype.ext (Prod.ext hf hg)

lemma Family.rank_pos (e : Family L M h F G) : 0<rho F G := by
  let _ := Module.Finite.of_injective _ e.injective_combined
  apply Module.finrank_pos_iff.mpr
  obtain ⟨z,p,hp⟩ := e.nonzero
  let w : projections F G := ⟨(F z,G z),Submodule.subset_span ⟨z,rfl⟩⟩
  refine ⟨w,0,?_⟩
  intro he
  have hz : (F z,G z)=(0,0) := congrArg Subtype.val he
  simp at hz
  exact hp.elim (fun hn => hn (congrFun hz.1 p)) (fun hn => hn (congrFun hz.2 p))

lemma Family.sum_on_support (e : Family L M h F G) (w : projections F G) (i : ℕ)
    (hi : i<L.card-h) :
    ∑ p ∈ moving (L+M) (F+G), (p:ℚ)^i * (w.val.1+w.val.2) p=0 := by
  rw [←Relation.moments e.sizes (e.projected w) i hi]
  apply Finset.sum_subset (moving_sub _ _)
  intro p _ hp
  rw [(e.projected_support w p).2.2 hp,mul_zero]

theorem Family.position_budget (e : Family L M h F G) :
    L.card-h+rho F G ≤ (moving (L+M) (F+G)).card := by
  let S := moving (L+M) (F+G)
  let x : Fin S.card → ℚ := fun i => ((S.equivFin.symm i).val:ℚ)
  have inj : Function.Injective x :=
    Nat.cast_injective.comp (Subtype.val_injective.comp S.equivFin.symm.injective)
  apply D7.Rank.positions x inj (combinedMap S F G) e.injective_combined _ e.rank_pos
  intro w i hi
  rw [←e.sum_on_support w i hi,←Finset.sum_attach S]
  exact S.equivFin.symm.sum_comp (fun p : S => (p.val:ℚ)^i*(w.val.1+w.val.2) p.val)

theorem Family.degree_budget (e : Family L M h F G) :
    M.card-h*(moving M G).card+rho F G ≤ L.card := by
  let S := moving M G
  have sub := moving_sub M G
  have cost : ∀ p ∈ S, h≤M.count p := fun _ hp =>
    moving_cost (fun z => (e.valid z).right) hp
  have hQ : residual M h S ∣ base M := ⟨_,(residual_factor sub cost).symm⟩
  have result := D7.Rank.degree_budget (trim_monic e.sizes.posL) (residual_monic M h S).ne_zero
    (base_at_zero e.sizes.right) hQ (numeratorMap L h F G) (offsetMap M h F G)
    (fun w => column M h w.val.2) e.injective_numerator
    (fun w => Relation.trim_strict e.sizes (e.projected w))
    (fun w => residual_divides sub cost _ (fun p => (e.projected_support w p).2.1))
    (fun w => Relation.cleared e.sizes (e.projected w)) e.rank_pos
  rw [trim_degree e.sizes.posL,Nat.sub_add_cancel e.sizes.posL] at result
  have hd := residual_degree sub cost
  change (residual M h S).natDegree + h*S.card=M.card at hd
  change M.card-h*S.card+Module.finrank ℚ (projections F G) ≤ L.card
  omega

theorem DifferentData.budgets {A B U V : Side} (e : DifferentData A B U V)
    (o : ChangeOrder A B U V h) :
    let F := differences A U h
    let G := differences B V h
    0<rho F G ∧
    A.card-h+rho F G ≤ (moving (profile A+profile B) (F+G)).card ∧
    B.card-h*(moving (profile B) G).card+rho F G ≤ A.card := by
  have w := e.family o
  simpa only [profile_card] using And.intro w.rank_pos (And.intro w.position_budget w.degree_budget)

end D7.RowRec
