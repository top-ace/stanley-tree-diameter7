import D7.StateWeights
import Mathlib.Algebra.CharZero.Infinite

/-!
# Separating endpoint degrees without partial fractions

Write each edge as (i,j) in nondecreasing order, subtracting one
from both degrees. Choose a remaining pair (c,d) by minimizing i+j
and then j. At x = T^(-c), y = T the order of its contribution is
d-c. Every other remaining pair has strictly larger order.
-/

noncomputable section
namespace D7.State

abbrev Ends := ℕ × ℕ
abbrev EdgeList := Multiset Ends

def chance (x y : ℚ) (i : ℕ) := x*y^i / (1+x*y^i)
def edgeScore (x y : ℚ) (p : Ends) := chance x y p.1 * chance x y p.2
def edgeSum (x y : ℚ) (s : EdgeList) := (s.map (edgeScore x y)).sum

def before (p q : Ends) : Prop :=
  p.1+p.2 ≤ q.1+q.2 ∧ (p.1+p.2 = q.1+q.2 → p.2 ≤ q.2)

def orderAt (c : ℕ) (q : Ends) := (q.1-c) + (q.2-c)
def bottomAt (c i : ℕ) (t : ℚ) := t^(c-i) + t^(i-c)
def termAt (p q : Ends) (t : ℚ) :=
  t^(orderAt p.1 q - (p.2-p.1)) / (bottomAt p.1 q.1 t * bottomAt p.1 q.2 t)
def sumAt (p : Ends) (s : EdgeList) (t : ℚ) := (s.map fun q => termAt p q t).sum

lemma first_pair {s : EdgeList} (hs : s ≠ 0) : ∃ p ∈ s, ∀ q ∈ s, before p q := by
  obtain ⟨p,hp,hl⟩ := Multiset.exists_min_image (fun p : Ends => p.1+p.2) hs
  let a := s.filter fun q => p.1+p.2 = q.1+q.2
  have ha : a ≠ 0 := by
    have h : p ∈ a := Multiset.mem_filter.mpr ⟨hp,rfl⟩
    exact fun e => Multiset.notMem_zero p (e ▸ h)
  obtain ⟨r,hr,hm⟩ := Multiset.exists_min_image Prod.snd ha
  obtain ⟨h₁,h₂⟩ := Multiset.mem_filter.mp hr
  refine ⟨r,h₁,fun q hq => ⟨h₂.ge.trans (hl q hq),fun e => ?_⟩⟩
  exact hm q (Multiset.mem_filter.mpr ⟨hq,h₂.trans e⟩)

lemma strict_order {p q : Ends} (hp : p.1 ≤ p.2) (h : before p q) :
    p.2-p.1 ≤ orderAt p.1 q ∧ (orderAt p.1 q = p.2-p.1 → q = p) := by
  unfold before at h
  unfold orderAt
  refine ⟨by omega,fun e => Prod.ext (by omega) (by omega)⟩

lemma bottom_pos (c i : ℕ) {t : ℚ} (ht : 0 ≤ t) : 0 < bottomAt c i t := by
  rcases le_total c i with h|h
  · rw [bottomAt,Nat.sub_eq_zero_of_le h,pow_zero]
    positivity
  rw [bottomAt,Nat.sub_eq_zero_of_le h,pow_zero]
  positivity

lemma scaled_chance (c i : ℕ) {t : ℚ} (ht : 0 < t) :
    chance (t^c)⁻¹ t i = t^(i-c) / bottomAt c i t := by
  have hp := (pow_pos ht c).ne'
  have hb := (bottom_pos c i ht.le).ne'
  have hx : 1 + (t^c)⁻¹ * t^i ≠ 0 := by positivity
  rw [chance,div_eq_div_iff hx hb,bottomAt]
  field_simp
  have e : t^i * t^(c-i) = t^(i-c) * t^c := by rw [←pow_add,←pow_add]; congr 1; omega
  linear_combination e

lemma scaled_pair {p q : Ends} (hp : p.1 ≤ p.2) (h : before p q) {t : ℚ} (ht : 0 < t) :
    edgeScore (t^p.1)⁻¹ t q = t^(p.2-p.1) * termAt p q t := by
  rw [edgeScore,scaled_chance _ _ ht,scaled_chance _ _ ht,div_mul_div_comm,←pow_add,
    termAt,←mul_div_assoc,←pow_add,Nat.add_sub_of_le (strict_order hp h).1]
  rfl

lemma scaled_sum {p : Ends} {s : EdgeList} (hp : p.1 ≤ p.2) (h : ∀ q ∈ s, before p q)
    {t : ℚ} (ht : 0 < t) :
    edgeSum (t^p.1)⁻¹ t s = t^(p.2-p.1) * sumAt p s t := by
  rw [edgeSum,sumAt,←Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => scaled_pair hp (h q hq) ht)

lemma constant_sum {p : Ends} {s : EdgeList} (hp : p.1 ≤ p.2) (h : ∀ q ∈ s, before p q) :
    sumAt p s 0 = (s.count p : ℚ) * termAt p p 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [sumAt]
  | cons q s ih =>
    have sub := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    rw [sumAt,Multiset.map_cons,Multiset.sum_cons,←sumAt,sub,Multiset.count_cons]
    by_cases he : p=q
    · subst q
      simp
      ring
    have b := strict_order hp (h q (Multiset.mem_cons_self _ _))
    have hn : orderAt p.1 q - (p.2-p.1) ≠ 0 :=
      (Nat.sub_pos_of_lt (b.1.lt_of_ne (fun e => he (b.2 e.symm).symm))).ne'
    simp [he,termAt,hn]

lemma constant_pair (p : Ends) : termAt p p 0 ≠ 0 := by
  have h : orderAt p.1 p = p.2-p.1 := by simp [orderAt]
  rw [termAt,h,Nat.sub_self,pow_zero]
  exact div_ne_zero one_ne_zero (mul_ne_zero (bottom_pos _ _ le_rfl).ne' (bottom_pos _ _ le_rfl).ne')

end D7.State

