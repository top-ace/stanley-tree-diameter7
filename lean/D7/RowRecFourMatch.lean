import D7.RowRecFourBase

/-!
# Four pairs: complementary supports and two moments

All scalar identities below are obtained from the actual coordinate
columns. A common monic record precludes a shared label in that pair.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def col (a : Row) (i : ℕ) : ℚ := (a.count i:ℚ)

lemma col_pos {a : Row} {i : ℕ} (h : i∈a) : 0<col a i :=
  Nat.cast_pos.mpr (Multiset.count_pos.mpr h)

lemma col_zero {a : Row} {i : ℕ} (h : i∉a) : col a i=0 := by
  rw [col,Multiset.count_eq_zero.mpr h,Nat.cast_zero]

lemma col_nonzero {a : Row} {i : ℕ} (h : col a i ≠ 0) : i∈a :=
  by_contra (fun e => h (col_zero e))

lemma col_form (c : Row) (i : ℕ) : form (coordinate i) c=col c i :=
  form_coordinate i c

structure Square (p : ℕ) (a b c d r s t u : Row) : Prop where
  data : FourData p (four a b c d) (four r s t u)
  ar : N a=N r
  bs : N b=N s
  ct : N c=N t
  du : N d=N u

variable {p i : ℕ} {a b c d r s t u : Row}

lemma four_swap (a b c d : Row) : four a b c d=four a b d c := by
  unfold four
  rw [Multiset.cons_swap c d]

lemma Square.swap (q : Square p a b c d r s t u) : Square p a b d c r s u t :=
  ⟨by rw [←four_swap a b c d,←four_swap r s t u]; exact q.data,q.ar,q.bs,q.du,q.ct⟩

lemma Square.no_share (q : Square p a b c d r s t u)
    {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (e : N x=N y)
    (hi : i∈x) : i∉y := by
  intro h
  exact q.data.separate x hx ((shared_root e hi h).symm ▸ hy)

lemma Square.forbid (q : Square p a b c d r s t u)
    {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (e : N x=N y)
    (hi : i∈a) (hj : i∈y) (all : ∀ z∈tests p, form z a=form z x) : False := by
  have ha := q.data.rw a (by simp [four])
  have ne : N a=N x := by
    apply powers_N (ha.trans (q.data.rw x hx).symm)
    intro j _ hlt
    exact all _ (test_power (hlt.trans_eq ha))
  exact q.no_share (by simp [four]) hy (ne.trans e) hi hj

lemma Square.mixed (q : Square p a b c d r s t u) (i : ℕ) (z : Vector) :
    col a i*form z a + (col b i*form z b + (col c i*form z c + col d i*form z d)) =
      col r i*form z r + (col s i*form z s + (col t i*form z t + col u i*form z u)) := by
  have h := q.data.low.mixed (coordinate i) z 1 1 (by decide) (by decide)
  simpa only [RowRec.mixed,four,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,pow_one,col_form] using h

lemma Square.first (q : Square p a b c d r s t u) (i : ℕ) :
    col a i+(col b i+(col c i+col d i))=col r i+(col s i+(col t i+col u i)) := by
  have h := q.data.low (coordinate i) 1 (by decide) (by decide)
  simpa [rowMoment,moment,four,Multiset.map_map,col_form] using h

lemma Square.second (q : Square p a b c d r s t u) (i : ℕ) :
    col a i^2+(col b i^2+(col c i^2+col d i^2))=col r i^2+(col s i^2+(col t i^2+col u i^2)) := by
  have h := q.data.low (coordinate i) 2 (by decide) (by decide)
  simpa [rowMoment,moment,four,Multiset.map_map,col_form] using h

lemma Square.weighted (q : Square p a b c d r s t u) (i : ℕ) {z : Vector} (hz : z∈tests p) :
    col a i*form z a + (col b i*form z b + (col c i*form z c + col d i*form z d)) =
      col r i*form z a + (col s i*form z b + (col t i*form z c + col u i*form z d)) := by
  have he := q.mixed i z
  have test {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (h : N x=N y) :
      form z x=form z y := N_test (q.data.rw x hx) (q.data.ru y hy) h hz
  rw [←test (by simp [four]) (by simp [four]) q.ar,←test (by simp [four]) (by simp [four]) q.bs,
    ←test (by simp [four]) (by simp [four]) q.ct,←test (by simp [four]) (by simp [four]) q.du] at he
  exact he

lemma Square.hit_pattern (q : Square p a b c d r s t u) (hi : i∈a) :
    (if i∈b then 1 else 0)+(if i∈c then 1 else 0)+(if i∈d then 1 else 0)=1 := by
  have he := (q.data.exact (by simp [four]) hi).1
  have empty : (hits 0 i).card=0 := by simp [hits]
  simp only [four,hits_cons,empty,ite_eq_left hi] at he
  omega

lemma Square.head_zeros (q : Square p a b c d r s t u) (hi : i∈a) (hb : i∈b) :
    col c i=0 ∧ col d i=0 ∧ col r i=0 ∧ col s i=0 := by
  have he := q.hit_pattern hi
  rw [ite_eq_left hb] at he
  refine ⟨col_zero (fun h => ?_),col_zero (fun h => ?_),
    col_zero (q.no_share (by simp [four]) (by simp [four]) q.ar hi),
    col_zero (q.no_share (by simp [four]) (by simp [four]) q.bs hb)⟩
  · rw [ite_eq_left h] at he; omega
  · rw [ite_eq_left h] at he; omega

lemma Square.head_pair (q : Square p a b c d r s t u) (hi : i∈a) (hb : i∈b) :
    (col a i=col t i ∧ col b i=col u i) ∨ (col a i=col u i ∧ col b i=col t i) := by
  obtain ⟨hc,hd,hr,hs⟩ := q.head_zeros hi hb
  have h₁ := q.first i
  have h₂ := q.second i
  simp only [hc,hd,hr,hs,add_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at h₁ h₂
  exact pair_power h₁ h₂

end D7.RowRec
