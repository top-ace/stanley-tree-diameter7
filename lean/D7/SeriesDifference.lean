import D7.ForwardDiff
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Filtered finite differences

A regular family loses at least one order in the scale at every
terminal difference. The first allowed coefficient has no dependence on
the remaining terminals. Multiplication on these coefficients is subset
convolution, including all multiplicities.
-/
noncomputable section
open PowerSeries
namespace D7.FD
open Trunk

variable {R : Type} [CommRing R]

def Regular (f : Row → R⟦X⟧) := ∀ L c : Row, X^L.card ∣ diff L f c
def top (f : Row → R⟦X⟧) (L : Row) : R := coeff L.card (diff L f 0)
def conv (f g : Row → R) (L : Row) : R :=
  (L.antidiagonal.map fun p => f p.1 * g p.2).sum

lemma top_at {f : Row → R⟦X⟧} (h : Regular f) (L c : Row) :
    coeff L.card (diff L f c) = top f L := by
  induction c using Multiset.induction_on with
  | empty => rfl
  | cons i c ih =>
    have a := X_pow_dvd_iff.mp (h (i ::ₘ L) c) L.card (by simp)
    rw [step,map_sub,sub_eq_zero] at a
    exact a.trans ih

lemma start {k l : ℕ} {a b : R⟦X⟧} (ha : X^k ∣ a) (hb : X^l ∣ b) :
    coeff (k+l) (a*b) = coeff k a * coeff l b := by
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  rw [mul_mul_mul_comm,←pow_add,mul_comm (X^(k+l)),mul_comm (X^k),mul_comm (X^l),
    coeff_mul_X_pow',coeff_mul_X_pow',coeff_mul_X_pow']
  simp [coeff_zero_eq_constantCoeff]

lemma divisible {α : Type} {m : ℕ} {A : Multiset α} {f : α → R⟦X⟧}
    (h : ∀ i ∈ A, X^m ∣ f i) : X^m ∣ (A.map f).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons i A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact dvd_add (h _ (Multiset.mem_cons_self ..)) (ih (fun _ a => h _ (Multiset.mem_cons_of_mem a)))

variable {f g b : Row → R⟦X⟧}

lemma Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s*g s) := by
  intro L c
  rw [product]
  apply divisible
  intro p hp
  rw [←split_size hp,pow_add]
  exact mul_dvd_mul (hf _ _) (hg _ _)

lemma top_mul (hf : Regular f) (hg : Regular g) :
    top (fun s => f s*g s)=conv (top f) (top g) := by
  funext L
  rw [top,product,map_multiset_sum,conv,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p hp
  simp only [Function.comp_apply]
  rw [←split_size hp,start (hf _ _) (hg _ _),top_at hf,top_at hg]

lemma Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s+g s) := by
  intro L c
  rw [plus]
  exact dvd_add (hf _ _) (hg _ _)

lemma Regular.scale (hf : Regular f) (r : R⟦X⟧) : Regular (fun s => r*f s) := by
  intro L c
  rw [scalar]
  exact dvd_mul_of_dvd_right (hf _ _) _

lemma const_reg (r : R⟦X⟧) : Regular (fun _ => r) := by
  intro L c
  induction L using Multiset.induction_on generalizing c with
  | empty => simp
  | cons i L ih =>
    have e : diff L (fun _ => r) (i ::ₘ c) = diff L (fun _ => r) c := rfl
    rw [step,e,sub_self]
    exact dvd_zero _

lemma reg_of_product (hf : Regular f) (h0 : ∀ c, constantCoeff (f c)=1)
    (e : ∀ c, f c*g c=b c) (hb : Regular b) : Regular g := by
  intro L
  induction L using Multiset.strongInductionOn with
  | _ L ih =>
    intro c
    have he := product L f g c
    rw [show (fun s => f s*g s)=b from funext e,parts,Multiset.map_cons,Multiset.sum_cons,
      empty] at he
    have ht : X^L.card ∣ ((L.antidiagonal.filter fun p => p.1≠0).map
        fun p => diff p.1 f (p.2+c)*diff p.2 g c).sum := by
      apply divisible
      intro p hp
      obtain ⟨h,hp⟩ := Multiset.mem_filter.mp hp
      have l : p.2 < L := by
        rw [←Multiset.mem_antidiagonal.mp h]
        exact lt_add_of_pos_left _ (bot_lt_iff_ne_bot.mpr hp)
      rw [←split_size h,pow_add]
      exact mul_dvd_mul (hf _ _) (ih _ l _)
    have u := dvd_sub (hb L c) ht
    rw [he,add_sub_cancel_right] at u
    have v := dvd_mul_of_dvd_left u ((f (L+c)).invOfUnit 1)
    rwa [mul_comm _ ((f (L+c)).invOfUnit 1),←mul_assoc,invOfUnit_mul _ _ (h0 _),one_mul] at v

end D7.FD
