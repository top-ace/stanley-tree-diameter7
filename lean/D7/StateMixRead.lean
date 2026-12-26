import D7.StateResponseRead

/-!
# Identifying one list of positive branches from two parent states

The outside weights can be arbitrary polynomials. Only their sum
at T=0 must be nonzero. A first difference of the branch products
survives both choices of parent state with the same coefficient.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def mixResponse (L : ℕ) (a b : Bi) (s : Multiset Tag) :=
  a*responseProd L false s + b*responseProd L true s

lemma mixture_vanish {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {a b : Bi} (hab : eval 0 (a+b) ≠ 0) (h : mixResponse L a b s=mixResponse L a b t) (n : ℕ) :
    X^n ∣ responseProd L false s - responseProd L false t := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := responseProd L false s - responseProd L false t
    let q := responseProd L true s - responseProd L true t
    have ht' : X^(n+1) ∣ q-p := switch_order hs ht he ih
    have e : X^(n+1) ∣ p*(a+b) := by
      refine (dvd_mul_of_dvd_left ht' (-b)).trans (dvd_of_eq ?_)
      unfold p q
      unfold mixResponse at h
      linear_combination -h
    have k := X_pow_dvd_iff.mp e n (Nat.lt_succ_self n)
    change X^n ∣ p at ih
    rw [lowest_product ih] at k
    exact step_dvd ih ((mul_eq_zero.mp k).resolve_right hab)

theorem mixture_recover {L : ℕ} (hL : 0 < L) {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {a b : Bi} (hab : eval 0 (a+b) ≠ 0) (h : mixResponse L a b s=mixResponse L a b t) : s=t := by
  apply response_recover hL hs ht he
  apply sub_eq_zero.mp
  ext i : 2
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (mixture_vanish hs ht he hab h (i+1)) i (Nat.lt_succ_self _)

def commonOrder (s t : Multiset Tag) :=
  Nat.factorial ((s+t).map fun j => j.2.card).sum

lemma order_ok {s t : Multiset Tag} (h : ∀ j ∈ s+t, 0 < j.2.card) :
    0 < commonOrder s t ∧ admissible (commonOrder s t) s ∧ admissible (commonOrder s t) t := by
  have e (j : Tag) (hj : j ∈ s+t) : 0 < j.2.card ∧ j.2.card ∣ commonOrder s t :=
    ⟨h j hj,Nat.dvd_factorial (h j hj)
      (Multiset.le_sum_of_mem ((Multiset.mem_map (f:=fun j : Tag => j.2.card)).mpr ⟨j,hj,rfl⟩))⟩
  exact ⟨Nat.factorial_pos _,fun j hj => e j (Multiset.mem_add.mpr (.inl hj)),
    fun j hj => e j (Multiset.mem_add.mpr (.inr hj))⟩

end D7.State

