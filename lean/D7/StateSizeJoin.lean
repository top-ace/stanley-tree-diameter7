import D7.StateSizeBase

/-!
# Cancelling the known powers in the size filter

The normalization depends only on the number of terminals below
positive parents and the known zero-row widths. For a bare centre
the unselected term is the product of the normalized left factors.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (p : ℕ) (l w : ℚ)

def sizePower (s : Side) := litCount s+((widths s).map fun d => min d p).sum
def markSideL (s : Side) :=
  selector p l w ^ (direct s).card * (1+X)^(direct s).sum *
  ((positive s).map (markLit p l w)).prod * ((zeroRows s).map (markLeft p l w)).prod
def markSideR (s : Side) :=
  (1+X)^Trunk.leaves s * lensRow l (direct s) *
  ((positive s).map fun j => markOrd p l w j.1 j.2).prod *
  ((zeroRows s).map (markRight p l w)).prod
def markSum (s : Side) := markSideL p l w s + markV l*markSideR p l w s
def markRoof (s t : Side) :=
  markSum p l w s*markSideR p l w t + markSideR p l w s*markSideL p l w t

lemma clear_left (s : Side) :
    levelL 0 (markB p l w) (1+X) (markV l) (markA p w) s =
      X^sizePower p s*markSideL p l w s := by
  rw [levelL,ground_zero,funext (mark_lit_low p l w),funext (mark_low p l w),
    Multiset.prod_map_mul,Multiset.prod_map_mul,product_powers,product_powers,
    markSideL,sizePower,widths,Multiset.map_map,litCount,pow_add,pow_add,markB,mul_pow]
  simp only [Function.comp_def]
  ring

lemma clear_right (s : Side) :
    levelR 0 (markB p l w) (1+X) (markV l) (markA p w) s =
      X^sizePower p s*markSideR p l w s := by
  rw [levelR,lens_row,funext (mark_lit_high p l w),funext (mark_high p l w),
    Multiset.prod_map_mul,Multiset.prod_map_mul,product_powers,product_powers,
    markSideR,sizePower,widths,Multiset.map_map,litCount,pow_add,pow_add]
  simp only [Function.comp_def]
  ring

lemma clear_roof (s t : Side) :
    roof (markB p l w) (1+X) (markV l) (markA p w) s t =
      X^(sizePower p s+sizePower p t)*markRoof p l w s t := by
  rw [roof,clear_right,clear_right,clear_left,clear_left,markRoof,markSum,pow_add]
  ring

variable {s t u v : Side}

lemma size_total (m : Match s t u v) (h : bothLit s t) :
    sizePower p s+sizePower p t = sizePower p u+sizePower p v := by
  have e := congrArg (fun a => (a.map (fun d => min d p)).sum) (packet_weights m h)
  simp only [Multiset.map_add,Multiset.sum_add] at e
  unfold sizePower
  rw [add_add_add_comm,lit_count_eq m h,e,add_add_add_comm]

theorem filter_eq (m : Match s t u v) (h : bothLit s t) (hp : 0<p) (hl : 0<l) :
    markRoof p l w s t = markRoof p l w u v := by
  have e := mark_eq p l w m h hp hl
  rw [clear_roof,clear_roof,size_total p m h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e

lemma mark_swap (s t : Side) : markRoof p l w s t = markRoof p l w t s := by
  unfold markRoof markSum
  ring

lemma mark_behind (s t : Side) :
    markV l * markRoof p l w s t =
      markSum p l w s * markSum p l w t - markSideL p l w s * markSideL p l w t := by
  unfold markRoof markSum
  ring

end D7.State
