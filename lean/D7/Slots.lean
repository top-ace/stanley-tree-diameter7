import D7.Partitions
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Assigning labelled occurrences to ordered blocks

For a single label, a choice is a family of pairwise disjoint subsets
of the actual positions. Its prescribed cardinalities may be zero.
Ordering the positions inside every block produces a single injection.
-/

noncomputable section
open scoped Classical
namespace D7.Partitions

variable {B : Type} (A : Type) (m : B → ℕ)

abbrev Choice :=
  {u : B → Set A //
    (∀ i, Nat.card (u i) = m i) ∧
    (∀ i j x, x ∈ u i → x ∈ u j → i=j)}

abbrev Ordered := Σ p : Choice A m, ∀ i : B, Fin (m i) ≃ (p.1 i)
abbrev Slots {B : Type} (m : B → ℕ) := Σ i : B, Fin (m i)

def assign (p : Ordered A m) : Slots m ↪ A where
  toFun x := (p.2 x.1 x.2).1
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change (p.2 i u).val = (p.2 j v).val at h
    have hij : i=j := p.1.2.2 i j _ (p.2 i u).2 (h.symm ▸ (p.2 j v).2)
    subst j
    have huv := (p.2 i).injective (Subtype.ext h)
    rw [huv]

theorem assign_injective : Function.Injective (assign A m) := by
  rintro ⟨p,f⟩ ⟨q,g⟩ h
  have eq (i : B) (x : Fin (m i)) : (f i x).val = (g i x).val :=
    congrArg (fun F : Slots m ↪ A => F ⟨i,x⟩) h
  have pq : p=q := by
    apply Subtype.ext
    funext i
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := (f i).surjective ⟨x,hx⟩
      have e : (g i u).val = x := (eq i u).symm.trans (congrArg Subtype.val hu)
      exact e ▸ (g i u).2
    · intro hx
      obtain ⟨u,hu⟩ := (g i).surjective ⟨x,hx⟩
      have e : (f i u).val = x := (eq i u).trans (congrArg Subtype.val hu)
      exact e ▸ (f i u).2
  subst q
  congr 1
  funext i
  exact Equiv.ext (fun x => Subtype.ext (eq i x))

theorem assign_surjective : Function.Surjective (assign A m) := by
  intro f
  let g (i : B) (x : Fin (m i)) := f ⟨i,x⟩
  have inj (i : B) : Function.Injective (g i) :=
    f.injective.comp (Function.Embedding.sigmaMk i).injective
  let u (i : B) := Set.range (g i)
  let e (i : B) : Fin (m i) ≃ u i := Equiv.ofInjective _ (inj i)
  have sz (i : B) : Nat.card (u i) = m i := by
    rw [Nat.card_congr (e i).symm, Nat.card_fin]
  have sep (i j : B) (x : A) (hi : x ∈ u i) (hj : x ∈ u j) : i=j := by
    obtain ⟨a,rfl⟩ := hi
    obtain ⟨b,h⟩ := hj
    exact (Sigma.mk.inj (f.injective h.symm)).1
  exact ⟨⟨⟨u,sz,sep⟩,e⟩,rfl⟩

theorem counting [Fintype A] [Fintype B] :
    Fintype.card (Choice A m) * (∏ i, (m i).factorial) =
    (Fintype.card A).descFactorial (∑ i, m i) := by
  let bij := Equiv.ofBijective (assign A m) ⟨assign_injective A m,assign_surjective A m⟩
  have h := Fintype.card_congr bij
  have fibre (p : Choice A m) : Fintype.card (∀ i, Fin (m i) ≃ (p.1 i)) =
      ∏ i, (m i).factorial := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have ec := p.2.1 i
    rw [Nat.card_eq_fintype_card] at ec
    let e := (Fintype.equivFinOfCardEq ec).symm
    rw [Fintype.card_equiv e,Fintype.card_fin]
  rw [Fintype.card_embedding_eq] at h
  unfold Ordered Slots at h
  simp only [Fintype.card_sigma,Fintype.card_fin,fibre,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at h
  exact h

end D7.Partitions
