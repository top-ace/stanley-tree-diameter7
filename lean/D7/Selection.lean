import D7.Slots
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The coefficient of a prescribed list of selected blocks

I indexes ordinary labels. B indexes the selected blocks, in order.
The position of the mark is an option, so it has no interchangeable
copies. The remaining set is partitioned into the unselected blocks.
-/

noncomputable section
open scoped Classical
namespace D7.Partitions

variable {I B A : Type}

def used {m : B → ℕ} (u : Choice A m) : Set A := {x | ∃ i, x ∈ u.1 i}

lemma used_count [Fintype B] [Fintype A] {m : B → ℕ} (u : Choice A m) :
    Fintype.card (used u) = ∑ b, m b := by
  let f : (Σ i : B, u.1 i) → used u := fun v => ⟨v.2.1,v.1,v.2.2⟩
  have hi : Function.Injective f := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have hval : p.val=q.val := congrArg Subtype.val h
    have e := u.2.2 i j _ p.2 (hval.symm ▸ q.2)
    subst j
    rw [show p=q from Subtype.ext hval]
  have hs : Function.Surjective f := by
    rintro ⟨x,⟨i,h⟩⟩
    exact ⟨⟨i,⟨x,h⟩⟩,rfl⟩
  rw [←Nat.card_eq_fintype_card, ←Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩),Nat.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => u.2.1 i)

lemma unused_count [Fintype B] [Fintype A] {m : B → ℕ} (u : Choice A m) :
    Fintype.card {x : A // x ∉ used u} = Fintype.card A - ∑ b, m b := by
  rw [Fintype.card_subtype_compl (fun x => x ∈ used u),used_count]

abbrev Plan (n : I → ℕ) (g : I → B → ℕ) :=
  ∀ i : I, Choice (Fin (n i)) (g i)

def markCount (e : Option B) : ℕ := if e.isSome then 1 else 0

abbrev Free {n : I → ℕ} {g : I → B → ℕ} (e : Option B) (u : Plan n g) :=
  (Σ i : I, {x : Fin (n i) // x ∉ used (u i)}) ⊕ Fin (1-markCount e)

variable [Fintype I] [Fintype B]

abbrev Selection (n : I → ℕ) (g : I → B → ℕ) (e : Option B) (k : ℕ) :=
  Σ u : Plan n g, Partition (Free e u) k

lemma free_card {n : I → ℕ} {g : I → B → ℕ} (e : Option B) (u : Plan n g) :
    Fintype.card (Free e u) = (∑ i, n i)+1-(∑ i, ∑ b, g i b)-markCount e := by
  have le (i : I) : ∑ b, g i b ≤ n i := by
    have h := Fintype.card_le_of_injective (Subtype.val : used (u i) → Fin (n i)) Subtype.val_injective
    rwa [used_count,Fintype.card_fin] at h
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => le i)
  unfold Free
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp only [unused_count,Fintype.card_fin]
  rw [Finset.sum_tsub_distrib _ (fun i _ => le i)]
  have bound : markCount e ≤ 1 := by cases e <;> simp [markCount]
  omega

lemma count_generic (A : Type) [Fintype A] (m : B → ℕ) :
    Nat.card (Choice A m) * (∏ i, (m i).factorial) =
    (Fintype.card A).descFactorial (∑ i, m i) := by
  rw [Nat.card_eq_fintype_card]
  exact counting A m

/-- k is the number of unselected blocks. This includes k=0. -/
theorem grouped_count (n : I → ℕ) (g : I → B → ℕ) (e : Option B) (k : ℕ) :
    Fintype.card (Selection n g e k) * (∏ i, ∏ b, (g i b).factorial) =
      (∏ i, (n i).descFactorial (∑ b, g i b)) *
      Nat.stirlingSecond ((∑ i, n i)+1-(∑ i, ∑ b, g i b)-markCount e) k := by
  have count :
      Fintype.card (Plan n g) * (∏ i, ∏ b, (g i b).factorial) =
      ∏ i, (n i).descFactorial (∑ b, g i b) := by
    unfold Plan
    rw [Fintype.card_pi,←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e := count_generic (Fin (n i)) (g i)
    rw [Fintype.card_fin] at e
    rw [←Nat.card_eq_fintype_card]
    exact e
  unfold Selection
  rw [Fintype.card_sigma]
  simp only [card_partitions,free_card,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [mul_right_comm,count]

/-- The list indexes actual nonempty, disjoint blocks. Equal numerical
block types do not identify distinct sets of positions. -/
theorem orders_of_blocks (b : B → Set A)
    (hne : ∀ i, (b i).Nonempty)
    (hsep : ∀ i j x, x ∈ b i → x ∈ b j → i=j) :
    Fintype.card (B ≃ Set.range b) = (Fintype.card B).factorial := by
  have hi : Function.Injective b := by
    intro i j h
    obtain ⟨x,hx⟩ := hne i
    exact hsep i j x hx (h ▸ hx)
  exact Fintype.card_equiv (Equiv.ofInjective b hi)

/-- A rational weight may include a cumulant sign and factorial. The
outer factorial counts the orderings of the chosen blocks. -/
theorem selected_coefficient (n : I → ℕ) (g : I → B → ℕ) (e : Option B)
    (k : ℕ) (weight : ℚ) :
    weight * Fintype.card (Selection n g e k) / (Fintype.card B).factorial =
    weight * (∏ i, ((n i).descFactorial (∑ b, g i b) : ℚ)) *
      Nat.stirlingSecond ((∑ i, n i)+1-(∑ i, ∑ b, g i b)-markCount e) k /
      ((Fintype.card B).factorial * (∏ i, ∏ b, ((g i b).factorial : ℚ))) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (grouped_count n g e k)
  push_cast at h
  have ha : (∏ i, ∏ b, ((g i b).factorial : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    exact fun b _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ((Fintype.card B).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  rw [mul_assoc, h, mul_assoc]

end D7.Partitions
