import D7.MomentData

/-!
# The two free moments and the intersection of the two hyperplanes
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace D7.Moments
open Ratio Low

def coords (k : ℕ) (a b e : ℚ) (i : ℕ) : ℚ :=
  if i=k then a else if i=k+1 then b else e^(k-1-i)

variable (p : Row) (s : ℚ)

lemma high_U (hp : 3≤p.card) (a b e : ℚ) :
    U p s (coords p.card a b e) =
      B p s 0*a + tailSum p s 1 (p.card-2) e := by
  rw [U,show p.card-1=p.card-2+1 by omega,Finset.sum_range_succ',add_comm]
  simp only [Nat.sub_zero,coords,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [ite_eq_right (by omega),ite_eq_right (by omega),show p.card-1-(p.card-(k+1))=k by omega]

lemma high_V (hp : 3≤p.card) (a b e : ℚ) :
    V p s (coords p.card a b e) =
      B p s 0*b+B p s 1*a+tailSum p s 2 (p.card-2) e := by
  unfold V
  have e1 : Finset.range p.card = Finset.range (p.card-1+1) := by rw [Nat.sub_add_cancel (by omega)]
  rw [e1,Finset.sum_range_succ',show p.card-1=p.card-2+1 by omega,Finset.sum_range_succ']
  have e2 : (∑ k ∈ Finset.range (p.card-2),
      B p s (k+1+1)*coords p.card a b e (p.card+1-(k+1+1))) =
      tailSum p s 2 (p.card-2) e := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coords,ite_eq_right (by omega),ite_eq_right (by omega),
      show p.card-1-(p.card+1-(k+1+1))=k by omega]
  rw [e2]
  simp [coords]
  ring

lemma lower_U {k : ℕ} (hp : p.card<k) (a b e : ℚ) :
    U p s (coords k a b e) =
      e^(k-1-p.card) * tailSum p s 0 (p.card-1) e := by
  rw [U,tailSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coords,ite_eq_right (by omega),ite_eq_right (by omega),
    show k-1-(p.card-i)=k-1-p.card+i by omega,pow_add,Nat.add_zero]
  ring

lemma next_V (hp : 2≤p.card) (a b e : ℚ) :
    V p s (coords (p.card+1) a b e) =
      B p s 0*a+tailSum p s 1 (p.card-1) e := by
  have e1 : Finset.range p.card = Finset.range (p.card-1+1) := by rw [Nat.sub_add_cancel (by omega)]
  rw [V,e1,Finset.sum_range_succ',add_comm]
  simp only [Nat.sub_zero,coords,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
    show p.card+1-1-(p.card+1-(i+1))=i by omega]

lemma lower_V {k : ℕ} (hp : p.card+1<k) (a b e : ℚ) :
    V p s (coords k a b e) =
      e^(k-2-p.card) * tailSum p s 0 p.card e := by
  rw [V,tailSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [coords,ite_eq_right (by omega),ite_eq_right (by omega),
    show k-1-(p.card+1-i)=k-2-p.card+i by omega,pow_add,Nat.add_zero]
  ring

def firstFree (e : ℚ) := -tailSum p s 1 (p.card-2) e / B p s 0
def secondFree (e : ℚ) :=
  -(B p s 1 * firstFree p s e + tailSum p s 2 (p.card-2) e) / B p s 0
def point (e : ℚ) := coords p.card (firstFree p s e) (secondFree p s e) e

theorem intersection (hp : 3≤p.card) (h : eval s (poly p) ≠ 0) (e : ℚ) :
    U p s (point p s e) = 0 ∧ V p s (point p s e) = 0 := by
  rw [point,high_U _ _ hp,high_V _ _ hp,firstFree,secondFree,firstFree,zero]
  constructor <;> field_simp <;> ring

lemma first_limit (hp : 3≤p.card) :
    Tendsto (firstFree p s) (𝓝[>] 0) (𝓝 (-L (poly p) s)) := by
  have a := (tail_limit p s 1 (count:=p.card-2) (by omega)).neg.div_const (B p s 0)
  unfold firstFree
  simpa only [zero,one,L,neg_div] using a

lemma second_limit (hp : 3≤p.card) (h : eval s (poly p)≠0) :
    Tendsto (secondFree p s) (𝓝[>] 0) (𝓝 (second (poly p) s)) := by
  have a := (((first_limit p s hp).const_mul (B p s 1)).add
    (tail_limit p s 2 (count:=p.card-2) (by omega))).neg.div_const (B p s 0)
  have e : -(B p s 1 * -L (poly p) s + B p s 2) / B p s 0 = second (poly p) s := by
    rw [one,two,zero,second,half,L]
    field_simp
    ring
  rw [e] at a
  exact a

end D7.Moments
