import D7.StateTangent

/-!
# Values and slopes for a single zero neighbourhood

The parameter z has normalized slope 1. The factor at a zero
vertex of weight d has normalized slope (1/y)^d. Thus the first
variation keeps only the sums of the terminal labels and simple
power sums of the zero weights.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def follow (y t : ℚ) := (1+y*t)/(1+t)
def shiftRatio (y t : ℚ) := ratio y t⁻¹
def weightSeries (x : ℚ) (l : Row) := (l.map fun d => x^d).sum
def markedSeries (x : ℚ) (l : Row) := (l.map fun d : ℕ => (d:ℚ)*x^d).sum

variable {y : ℚ}

lemma follow_eq (y : ℚ) {t : ℚ} (ht : 0 < t) : y+t⁻¹ = follow y t * (1+t⁻¹) := by
  have h : 1+t ≠ 0 := by positivity
  unfold follow
  field_simp
  ring

lemma follow_tangent (y : ℚ) : tangent y (follow y) 1 1 := by
  refine ⟨1+C y*X,1+X,by simp,?_,by simp,?_⟩
  · intro t ht
    have h : 1+t ≠ 0 := by positivity
    simp [follow,eval_mul,div_mul_cancel₀ _ h]
  simp [coeff_one]

lemma shift_tangent (hy : 0 < y) (d : ℕ) :
    tangent y (fun t => shiftRatio y t d) 1 (y⁻¹^d) := by
  refine ⟨C y*X+C (y^d),X+C (y^d),by simp [(pow_pos hy d).ne'],?_,by simp,?_⟩
  · intro t ht
    have hn := normal_pos hy (inv_pos.mpr ht) d
    unfold normal at hn
    simp only [shiftRatio,ratio,normal,eval_add,eval_X,eval_C,eval_mul]
    field_simp
  simp [inv_pow]
  have h := (pow_pos hy d).ne'
  field_simp
  ring

lemma labels_tangent (y : ℚ) (c : Row) :
    tangent y (fun t => labelsAt (follow y t) c) c.card c.sum := by
  have h := tangent.multisum (y:=y) (f:=fun t i => follow y t ^ i)
    (a:=fun _ => 1) (d:=fun i : ℕ => (i:ℚ)) c
    (fun i _ => by simpa using (follow_tangent y).power i)
  simpa [labelsAt,Multiset.map_const',←Nat.cast_multiset_sum] using h

lemma width_tangent (hy : 0 < y) (l : Row) :
    tangent y (fun t => (l.map (shiftRatio y t)).prod) 1 (weightSeries y⁻¹ l) :=
  tangent.multiprod (f:=shiftRatio y) (d:=fun i => y⁻¹^i) l (fun i _ => shift_tangent hy i)

lemma dark_tangent (hy : 0 < y) (s : Side) :
    tangent y (fun t => darkTotal (follow y t) (shiftRatio y t) s)
      (widths s).sum (markedSeries y⁻¹ (widths s) + ((zeroRows s).sum.sum:ℚ)) := by
  have h := tangent.multisum (y:=y)
    (f:=fun t c => shiftRatio y t c.card * labelsAt (follow y t) c)
    (a:=fun c : Row => (c.card:ℚ)) (d:=fun c => (c.card:ℚ) * y⁻¹^c.card + c.sum)
    (zeroRows s) (fun c _ => by
      simpa only [one_mul,mul_comm (y⁻¹^c.card)] using
        (shift_tangent hy c.card).mul (labels_tangent y c))
  have e : ((zeroRows s).map fun c => (c.sum:ℚ)).sum = ((zeroRows s).sum.sum:ℚ) := by
    generalize zeroRows s = l
    induction l using Multiset.induction_on with
    | empty => simp
    | cons c l ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,
        Multiset.sum_add,Nat.cast_add]
  rw [Multiset.sum_map_add,e] at h
  rw [markedSeries,Nat.cast_multiset_sum,widths,Multiset.map_map,Multiset.map_map]
  exact h

end D7.State

