import D7.RowRecBudget

/-!
# Nonvanishing of reciprocal moments at the minimal support size

Subtract x times a moment from its predecessor. This removes x and
lowers the number of required polynomial moments by one. With positive
sizes the resulting recursion controls the sign at every inverse power.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def inverseMoment (S : Finset ℕ) (f : Vector) (k : ℕ) :=
  ∑ p ∈ S, f p/(p:ℚ)^k

def removePoint (x : ℕ) (f : Vector) (p : ℕ) := ((p:ℚ)-x)*f p

lemma remove_inverse {S : Finset ℕ} {x : ℕ} (hx : x∉S) (f : Vector)
    (pos : ∀ p ∈ insert x S, 0<p) (k : ℕ) :
    inverseMoment S (removePoint x f) (k+1) =
      inverseMoment (insert x S) f k - (x:ℚ)*inverseMoment (insert x S) f (k+1) := by
  have eq : inverseMoment (insert x S) (removePoint x f) (k+1) =
      inverseMoment S (removePoint x f) (k+1) := by
    rw [inverseMoment,Finset.sum_insert hx,removePoint,sub_self,zero_mul,zero_div,zero_add]
    rfl
  rw [←eq,inverseMoment,inverseMoment,inverseMoment,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hn : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr (pos p hp).ne'
  rw [removePoint,pow_succ]
  field_simp

lemma remove_polynomial {S : Finset ℕ} {x : ℕ} (hx : x∉S) (f : Vector) (k : ℕ) :
    ∑ p ∈ S, (p:ℚ)^k*removePoint x f p =
      (∑ p ∈ insert x S, (p:ℚ)^(k+1)*f p) -
        (x:ℚ)*∑ p ∈ insert x S, (p:ℚ)^k*f p := by
  rw [Finset.sum_insert hx,Finset.sum_insert hx,mul_add,add_sub_add_comm,
    pow_succ,show (x:ℚ)^k*x*f x-x*(x^k*f x)=0 by ring,zero_add,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [removePoint,pow_succ]
  ring

theorem inverse_sign (S : Finset ℕ) (f : Vector) (ne : S.Nonempty)
    (pos : ∀ p ∈ S, 0<p) (nz : ∀ p ∈ S, f p≠0)
    (mom : ∀ i, i+1<S.card → ∑ p ∈ S, (p:ℚ)^i*f p=0) :
    ∃ a : ℚ, ∀ k : ℕ, 0<k → 0<a*inverseMoment S f k := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp at ne
  | @insert x S hx ih =>
    have px : 0<(x:ℚ) := Nat.cast_pos.mpr (pos x (Finset.mem_insert_self _ _))
    rcases S.eq_empty_or_nonempty with rfl|hs
    · refine ⟨f x,fun k _ => ?_⟩
      have h := nz x (Finset.mem_insert_self _ _)
      rw [inverseMoment,show insert x (∅ : Finset ℕ)={x} by rfl,Finset.sum_singleton,←mul_div_assoc,←sq]
      exact div_pos (sq_pos_of_ne_zero h) (pow_pos px k)
    have hcard := Finset.card_pos.mpr hs
    have hc := Finset.card_insert_of_notMem hx
    have positive : ∀ p ∈ S, 0<p := fun p hp => pos p (Finset.mem_insert_of_mem hp)
    have active' : ∀ p ∈ S, removePoint x f p ≠ 0 := by
      intro p hp
      have hne : p≠x := fun e => hx (e ▸ hp)
      exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
        (nz p (Finset.mem_insert_of_mem hp))
    have lower (i : ℕ) (hi : i+1<S.card) :
        ∑ p ∈ S, (p:ℚ)^i*removePoint x f p=0 := by
      rw [remove_polynomial hx,mom (i+1) (by omega),mom i (by omega),mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih (removePoint x f) hs positive active' lower
    have hzero : inverseMoment (insert x S) f 0=0 := by
      simpa [inverseMoment] using mom 0 (by omega)
    refine ⟨-a,?_⟩
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ihk =>
      intro _
      have le : 0≤ -a*inverseMoment (insert x S) f k := by
        rcases eq_zero_or_pos k with rfl|hk
        · simp [hzero]
        · exact (ihk hk).le
      have step := ha (k+1) (by omega)
      rw [remove_inverse hx f pos] at step
      apply pos_of_mul_pos_right _ px.le
      linear_combination le+step

theorem inverse_nonzero (L : Multiset ℕ) (f : Vector) (ne : (active L f).Nonempty)
    (pos : ∀ p ∈ L, 0<p)
    (mom : ∀ i, i+1<(active L f).card → atInfinity L f i=0) (k : ℕ) (hk : 0<k) :
    fractions L k f 0 ≠ 0 := by
  obtain ⟨a,ha⟩ := inverse_sign (active L f) f ne
    (fun p hp => pos _ (active_mem.mp hp).1) (fun _ hp => (active_mem.mp hp).2)
    (fun i hi => (active_sum L f i).trans (mom i hi))
  have he : fractions L k f 0 = inverseMoment (active L f) f k := by
    rw [fractions_active]
    simp [inverseMoment]
  rw [he]
  exact right_ne_zero_of_mul (ha k hk).ne'

end D7.RowRec
