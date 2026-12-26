import D7.StateMonic

/-!
# Recognizing centres with at least two children

On an unpadded row the linear coefficient divided by the constant
coefficient is minus the sum of all terminal labels. It cannot
vanish on a child. A centre has exactly as many zero roots as it
has children, so a vanishing linear coefficient identifies those
centres whose full rows are determined.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (monicRow N reciprocal)

lemma unpadded_linear {c : Row} (h : ∀ i ∈ c, 0 < i) :
    (monicRow c).coeff 0 ≠ 0 ∧
    (monicRow c).coeff 1 = -(c.sum : ℚ) * (monicRow c).coeff 0 := by
  induction c using Multiset.induction_on with
  | empty => simp [monicRow,coeff_one]
  | cons i c ih =>
    obtain ⟨ha,hb⟩ := ih (fun j hj => h j (Multiset.mem_cons_of_mem hj))
    have hi : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h i (Multiset.mem_cons_self _ _)).ne'
    have e : monicRow (i ::ₘ c) = (X-C (reciprocal i))*monicRow c := by simp [monicRow]
    have f : (monicRow (i ::ₘ c)).coeff 0 = -(i:ℚ)⁻¹ * (monicRow c).coeff 0 := by
      rw [e,coeff_zero_eq_eval_zero,eval_mul]
      simp [reciprocal,coeff_zero_eq_eval_zero]
    rw [f]
    refine ⟨mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hi)) ha,?_⟩
    rw [e,sub_mul,coeff_sub,coeff_X_mul _ 0,coeff_C_mul,hb,
      Multiset.sum_cons,Nat.cast_add,reciprocal]
    field_simp
    ring

lemma child_linear {s : Side} {b : Limb} (hb : b ∈ children s) :
    (N (row b)).coeff 1 ≠ 0 := by
  have hn := (Multiset.mem_filter.mp hb).2
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hn
  have hs := (row_pos b i hi).trans_le (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi)
  obtain ⟨a,b'⟩ := unpadded_linear (row_pos b)
  rw [N,coeff_sub,coeff_C,ite_eq_right one_ne_zero,sub_zero,b']
  exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hs.ne')) a

lemma centre_full {s : Side} (hs : Alive s) :
    N (centralRow s) = monicRow (centralRow s) := by
  have hm : (0:ℕ) ∈ centralRow s :=
    Multiset.mem_add.mpr (.inl (Multiset.count_pos.mp (by
      rw [Multiset.count_replicate_self]; exact Multiset.card_pos.mpr hs)))
  have h := RowRec.row_root hm
  rw [show reciprocal 0 = 0 by simp [reciprocal]] at h
  rw [N,coeff_zero_eq_eval_zero,h,map_zero,sub_zero]

lemma centre_linear {s : Side} (hs : Alive s) :
    (N (centralRow s)).coeff 1 = 0 ↔ 2 ≤ (children s).card := by
  have hp := Multiset.card_pos.mpr hs
  have h0 := (unpadded_linear (c:=direct s) (fun _ => direct_pos s)).1
  have h : monicRow (centralRow s) = X^(children s).card * monicRow (direct s) := by
    rw [centralRow,RowRec.monicRow_add]
    simp [monicRow,reciprocal]
  rw [centre_full hs,h,coeff_X_pow_mul']
  by_cases he : (children s).card=1
  · simp [he,h0]
  have he' : 2 ≤ (children s).card := by omega
  rw [ite_eq_right (by omega : ¬(children s).card ≤ 1)]
  exact iff_of_true rfl he'

def recoverCentre (p : Uni) : Row :=
  if p.coeff 1 = 0 then Function.invFun monicRow p else 0

def hint (s : Side) : Row :=
  if 2 ≤ (children s).card then centralRow s else 0

lemma recover_hint {s : Side} (hs : Alive s) : recoverCentre (N (centralRow s)) = hint s := by
  simp only [recoverCentre,centre_linear hs]
  rw [centre_full hs,
    Function.leftInverse_invFun RowRec.monicRow_injective,hint]

lemma hint_map {s : Side} (hs : Alive s) :
    ((rows s).map N).map recoverCentre =
      {hint s} + Multiset.replicate (children s).card 0 := by
  rw [rows,Multiset.map_cons,Multiset.map_cons,recover_hint hs,Multiset.singleton_add,
    Multiset.map_map,Multiset.map_map,←Multiset.map_const']
  apply congrArg (hint s ::ₘ ·)
  exact Multiset.map_congr rfl fun b hb => ite_eq_right (child_linear hb)

lemma hint_count {s : Side} (hs : Alive s) : max 1 ((hint s).count 0) = (children s).card := by
  have h : (direct s).count 0 = 0 :=
    Multiset.count_eq_zero.mpr fun hp => Nat.lt_irrefl 0 (direct_pos s hp)
  have hp := Multiset.card_pos.mpr hs
  by_cases hc : 2 ≤ (children s).card
  · rw [hint,ite_eq_left hc,centralRow,Multiset.count_add,Multiset.count_replicate_self,h,add_zero]
    omega
  rw [hint,ite_eq_right hc,Multiset.count_zero]
  omega

end D7.State

