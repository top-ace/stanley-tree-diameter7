import Mathlib.Order.Setoid.Partition.Card
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma

/-!
# Set partitions of a finite set of positions

We count equivalence relations directly. A map to k colours amounts to
a partition and an injection from its blocks to the colours. The falling
factorial expansion is triangular, including at the empty set.
-/

noncomputable section
open scoped Classical
namespace D7.Partitions

variable (A : Type) [Fintype A]

instance setoidFintype : Fintype (Setoid A) :=
  Fintype.ofInjective (fun s : Setoid A => s.r) (by
    intro s t h
    apply Setoid.ext
    intro x y
    exact Iff.of_eq (congrFun (congrFun h x) y))

def number (s : Setoid A) := Fintype.card (Quotient s)
abbrev Partition (j : ℕ) := {s : Setoid A // number A s = j}

lemma number_le (s : Setoid A) : number A s ≤ Fintype.card A :=
  Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective

def withColours (k : ℕ) : (Σ s : Setoid A, Quotient s ↪ Fin k) ≃ (A → Fin k) :=
  Equiv.ofBijective (fun p a => p.2 (Quotient.mk p.1 a)) (by
    constructor
    · rintro ⟨s,f⟩ ⟨t,g⟩ h
      change (fun a => f (Quotient.mk s a)) = (fun a => g (Quotient.mk t a)) at h
      have st : s=t := by
        apply Setoid.ext
        intro x y
        have e (a : A) : f (Quotient.mk s a) = g (Quotient.mk t a) := congrFun h a
        constructor
        · intro hs
          apply Quotient.exact (s:=t)
          apply g.injective
          rw [←e,←e,Quotient.sound (s:=s) hs]
        · intro ht
          apply Quotient.exact (s:=s)
          apply f.injective
          rw [e,e,Quotient.sound (s:=t) ht]
      subst t
      congr 1
      apply Function.Embedding.ext
      intro q
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
      exact congrFun h a
    · intro f
      let e : Quotient (Setoid.ker f) ↪ Fin k :=
        (Setoid.quotientKerEquivRange f).toEmbedding.trans
          (Function.Embedding.subtype (· ∈ Set.range f))
      exact ⟨⟨Setoid.ker f,e⟩,rfl⟩)

theorem falling_expansion (k : ℕ) :
    (∑ j ∈ Finset.range (Fintype.card A + 1),
      Fintype.card (Partition A j) * k.descFactorial j) = k ^ Fintype.card A := by
  have h := Fintype.card_congr (withColours A k)
  simp only [Fintype.card_sigma,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fun] at h
  have bounds : ∀ s ∈ (Finset.univ : Finset (Setoid A)),
      number A s ∈ Finset.range (Fintype.card A+1) :=
    fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (number_le A s))
  rw [←h,←Finset.sum_fiberwise_of_maps_to bounds]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Fintype.card_subtype]
  calc
    _ = ∑ _s ∈ Finset.univ.filter (fun s => number A s = j), k.descFactorial j := by
      rw [Finset.sum_const,smul_eq_mul]
    _ = _ := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [←(Finset.mem_filter.mp hs).2]
      rfl

lemma unique_expansion (n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ k, (∑ j ∈ Finset.range (n+1), f j * Nat.descFactorial k j) =
      ∑ j ∈ Finset.range (n+1), g j * Nat.descFactorial k j) :
    ∀ j ≤ n, f j = g j := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have shorten (a : ℕ → ℕ) :
        (∑ j ∈ Finset.range (k+1), a j * Nat.descFactorial k j) =
        ∑ j ∈ Finset.range (n+1), a j * Nat.descFactorial k j := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero]
    have h0 := h k
    rw [←shorten,←shorten,Finset.sum_range_succ,Finset.sum_range_succ,Nat.descFactorial_self] at h0
    have low : (∑ j ∈ Finset.range k, f j * Nat.descFactorial k j) =
        ∑ j ∈ Finset.range k, g j * Nat.descFactorial k j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [ih j (Finset.mem_range.mp hj) (le_trans (Finset.mem_range.mp hj).le hk)]
    rw [low] at h0
    exact Nat.mul_right_cancel (Nat.factorial_pos k) (Nat.add_left_cancel h0)

theorem card_partitions (j : ℕ) :
    Fintype.card (Partition A j) = Nat.stirlingSecond (Fintype.card A) j := by
  by_cases hj : j ≤ Fintype.card A
  · apply unique_expansion (Fintype.card A) (fun i => Fintype.card (Partition A i))
      (Nat.stirlingSecond (Fintype.card A)) _ j hj
    intro k
    exact (falling_expansion A k).trans (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k _)
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun s => hj (s.2 ▸ number_le A s.1)⟩

end D7.Partitions
