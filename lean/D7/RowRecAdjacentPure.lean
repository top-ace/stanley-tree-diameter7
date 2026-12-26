import D7.QuietOne

/-!
# A proportion occurring at two consecutive widths

Coprimality forces every nonzero count in the smaller row to equal
its whole width. The normalized form is then one pure monomial.
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open State (proportion collapsed)

variable {a b p : ℕ} {c d : Row}

lemma adjacent_power (hc : c.card=p) (hd : d.card=p+1) (hp : 0<p)
    (e : proportion c=proportion d) : ∃ i, proportion c=curve i := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero
    (Multiset.card_pos.mp (hp.trans_eq hc.symm))
  have h := State.prop_cross e (by omega) (by omega) i
  rw [hc,hd,Nat.add_mul,one_mul] at h
  have ht : p ∣ p*c.count i+c.count i := by rw [h];exact dvd_mul_right _ _
  have dvd : p ∣ c.count i := (Nat.dvd_add_right (Nat.dvd_mul_right p (c.count i))).mp ht
  have tot : c.count i=c.card := (Multiset.count_le_card _ _).antisymm
    (hc.trans_le (Nat.le_of_dvd (Multiset.count_pos.mpr hi) dvd))
  have hmap : c.map curve=c.map (fun _ => curve i) :=
    Multiset.map_congr rfl fun j hj => congrArg curve ((Multiset.count_eq_card.mp tot) j hj).symm
  refine ⟨i,?_⟩
  rw [proportion,form,hmap,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,←mul_assoc,
    ←map_natCast C,←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),map_one,one_mul]

lemma adjacent_collapsed (hc : c.card=p) (hd : d.card=p+1) (hp : 0<p)
    (e : collapsed a b c=collapsed a b d) : ∃ i, collapsed a b d=curve i := by
  rw [←e]
  exact adjacent_power (by rw [merge,Multiset.card_map,hc]) (by rw [merge,Multiset.card_map,hd])
    hp e

def pureRatios (M : Multiset Poly) := ∀ f ∈ M, ∃ i, f=curve i

lemma curve_inj : Function.Injective curve := by
  intro i j e
  simpa only [curve,natDegree_X_pow] using congrArg natDegree e

lemma pure_coeff {M : Multiset Poly} (h : pureRatios M) (i : ℕ) :
    M.sum.coeff i=(M.count (curve i):ℚ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f M ih =>
    obtain ⟨j,rfl⟩ := h _ (Multiset.mem_cons_self ..)
    rw [Multiset.sum_cons,coeff_add,ih (fun q hq => h _ (Multiset.mem_cons_of_mem hq)),
      Multiset.count_cons]
    simp only [curve_inj.eq_iff]
    rw [curve,coeff_X_pow]
    split <;> simp [add_comm]

lemma pure_inj {M N : Multiset Poly} (hm : pureRatios M) (hn : pureRatios N)
    (eq : M.sum=N.sum) : M=N := by
  apply Multiset.ext.mpr
  intro f
  by_cases hf : ∃ i, f=curve i
  · obtain ⟨i,rfl⟩ := hf
    apply Nat.cast_injective (R:=ℚ)
    rw [←pure_coeff hm,←pure_coeff hn,eq]
  rw [Multiset.count_eq_zero.mpr (fun h => hf (hm f h)),
    Multiset.count_eq_zero.mpr (fun h => hf (hn f h))]

end D7.RowRec
