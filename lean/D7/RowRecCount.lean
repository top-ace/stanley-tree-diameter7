import D7.RowRecInfinity
import D7.RankBudget
import D7.Bounds

/-!
# Counting the support of the combined change

Moments at infinity give the lower bound by a finite Vandermonde
matrix. Every occupied size accounts for at least l rows, and a
singleton can never be occupied because its whole pair was supplied.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def active (L : Multiset ℕ) (f : ℕ → ℚ) := L.toFinset.filter fun p => f p ≠ 0

lemma active_mem {L : Multiset ℕ} {f : ℕ → ℚ} {p : ℕ} :
    p ∈ active L f ↔ p∈L ∧ f p ≠ 0 := by simp [active]

lemma active_sum (L : Multiset ℕ) (f : ℕ → ℚ) (i : ℕ) :
    ∑ p ∈ active L f, (p:ℚ)^i * f p = atInfinity L f i := by
  apply Finset.sum_filter_of_ne
  intro p _ h he
  exact h (by rw [he,mul_zero])

lemma active_counts (L : Multiset ℕ) (f : ℕ → ℚ) :
    ∑ p ∈ active L f, L.count p ≤ L.card := by
  have hs := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hs.le

lemma vandermonde_at (S : Finset ℕ) (f : ℕ → ℚ)
    (mom : ∀ i, i<S.card → ∑ p ∈ S, (p:ℚ)^i*f p=0) :
    ∀ p ∈ S, f p=0 := by
  let e := S.equivFin.symm
  let x : Fin S.card → ℚ := fun i => ((e i).val:ℚ)
  let w : Fin S.card → ℚ := fun i => f (e i).val
  have inj : Function.Injective x :=
    Nat.cast_injective.comp (Subtype.val_injective.comp e.injective)
  have he : w=0 := by
    apply D7.Rank.vandermonde_zero x w inj
    intro i
    rw [←mom i.val i.isLt,←Finset.sum_attach S]
    exact e.sum_comp (fun p : S => (p.val:ℚ)^i.val*f p.val)
  intro p hp
  obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
  have h := congrFun he i
  simpa [w,hi] using h

lemma support_lower {L : Multiset ℕ} {f : ℕ → ℚ} {d : ℕ}
    (ne : ∃ p ∈ L, f p≠0) (mom : ∀ i, i<d → atInfinity L f i=0) :
    d+1 ≤ (active L f).card := by
  by_contra! h
  obtain ⟨p,hp,nz⟩ := ne
  apply nz
  apply vandermonde_at (active L f) f _ p (active_mem.mpr ⟨hp,nz⟩)
  intro i hi
  rw [active_sum,mom i (by omega)]

lemma active_cost {L : Multiset ℕ} {f : ℕ → ℚ} {l : ℕ}
    (cost : ∀ p ∈ active L f, l≤L.count p) :
    (active L f).card*l ≤ L.card := by
  have h := Finset.sum_le_sum cost
  rw [Finset.sum_const,smul_eq_mul] at h
  exact h.trans (active_counts L f)

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma Obstruction.many (e : Obstruction L j l f g c T) :
    L.card-(j+l)+1≤(active L c).card := by
  apply support_lower _ e.moments
  by_contra! hz
  apply e.nonzero
  rw [column]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Multiset.toFinset_add,Finset.union_idempotent] at hp
  rw [hz p (Multiset.mem_toFinset.mp hp),map_zero,zero_mul]

lemma Obstruction.cost (e : Obstruction L j l f g c T) (p : ℕ) (hp : p ∈ active L c) :
    l≤L.count p := by
  by_contra! lt
  exact (active_mem.mp hp).2 (short_total e.total e.both (by omega) (Or.inr (e.right _ lt)))

lemma Obstruction.at_least_two (e : Obstruction L j l f g c T) : 2≤l := by
  have h (p : ℕ) (hp : p∈active L c) : 2≤L.count p := by
    obtain ⟨hm,ne⟩ := active_mem.mp hp
    have hpos := Multiset.count_pos.mpr hm
    have hne : L.count p≠1 := fun h => ne (e.single p h)
    omega
  have hc := active_cost h
  have he := e.many
  have hl := e.limit
  have hj := e.start
  have hjl := e.order
  omega

theorem Obstruction.cases (e : Obstruction L j l f g c T) :
    (L.card=j+l+1 ∧ l-1≤j ∧ (active L c).card=2) ∨
    (L.card=6 ∧ j=2 ∧ l=2 ∧ (active L c).card=3) := by
  have h := e.limit
  have res := D7.Bounds.equal_profiles (d:=L.card-(j+l)) (by omega)
    e.at_least_two e.order e.many ((active_cost e.cost).trans (by omega))
  omega

end D7.RowRec
