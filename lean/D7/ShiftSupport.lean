import D7.CommonTerm
import D7.Selection

/-!
# Positive shifts of selected blocks

The input p is one collected monomial of A_h. The derivative removes
the aggregate label vector, and powers of (1+y) can restore at most
those exponents, together with an arbitrary power at the root. Each
selected numerator has to contribute at least one copy of its new index.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Initial

def labelSum (m : Mon) : ℕ := ∑ i ∈ m.support, ofDual i * m i

lemma label_le {i : ℕ} {m : Mon} (h : expAt m i ≠ 0) : i ≤ labelSum m := by
  have t : toDual i ∈ m.support := Finsupp.mem_support_iff.mpr h
  calc
    i ≤ i * m (toDual i) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    _ ≤ labelSum m := Finset.single_le_sum (f:=fun k => ofDual k * m k)
      (fun _ _ => Nat.zero_le _) t

/-- A selected singleton can consist solely of the marked position. -/
structure Blocks (p : Entry) where
  r : ℕ
  hr : 0 < r
  root : 0 < p.1
  labels : Fin r → Mon
  mark : Option (Fin r)
  nonempty : ∀ b, mark=some b ∨ ∃ i : ℕ, 0 < i ∧ expAt (labels b) i ≠ 0
  restored : Mon
  bound : restored ≤ ∑ b, labels b
  rootPower : ℕ
  powers : Fin r → ℕ
  positive : ∀ b, 0 < powers b

variable {p : Entry} (s : Blocks p) (d : ℕ)

def index (b : Fin s.r) : ℕ :=
  p.1 + labelSum (s.labels b) + if s.mark = some b then d else 0

lemma above (hd : d>0) (b : Fin s.r) : p.1 < index s d b := by
  rcases s.nonempty b with h | ⟨i,hi,hj⟩
  · simp [index,h]
    omega
  · have h := label_le hj
    unfold index
    omega

lemma gone (i : ℕ) (hi : ∀ b, index s d b ≤ i) :
    expAt (∑ b, s.labels b) i = 0 := by
  unfold expAt
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_contra h
  have e : i ≤ labelSum (s.labels b) := label_le (i:=i) h
  have hn := hi b
  have hp := s.root
  unfold index at hn
  omega

def corrected : Mon :=
  p.2 - (∑ b, s.labels b) + (s.restored + Finsupp.single (toDual p.1) s.rootPower) +
    ∑ b, Finsupp.single (toDual (index s d b)) (s.powers b)

theorem correction_support (hd : 0 < d) : Produced p (corrected s d) := by
  have nz : Nonempty (Fin s.r) := ⟨⟨0,s.hr⟩⟩
  apply marked_blocks p (index s d) s.powers _ _ (above s d hd) s.positive
  intro i hi
  have h := gone s d i hi
  refine ⟨h,?_⟩
  have lt := (above s d hd ⟨0,s.hr⟩).trans_le (hi _)
  have le := s.bound (toDual i)
  unfold expAt at *
  rw [h] at le
  rw [Finsupp.add_apply,Nat.eq_zero_of_le_zero le,Finsupp.single_eq_of_ne]
  · rfl
  · exact fun eq => lt.ne' (congrArg ofDual eq)

variable {j : ℕ} (a : Input j)

/-- The shifted series can have unbounded degree. Each nonzero change
of a coefficient must arise from one of the selected-block terms. -/
theorem all_shifts (R : ℕ → Series)
    (expansion : ∀ d, 0<d → ∀ m, R d m ≠ base a m →
      ∃ p ∈ a.terms, ∃ s : Blocks p, corrected s d = m) :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ d, 0<d → InitialTerm (R d) m c := by
  have h : ∀ d : {d : ℕ // 0<d}, ∀ m, R d.val m ≠ base a m →
      ∃ p ∈ a.terms, Produced p m := by
    intro d m ne
    obtain ⟨q,hq,s,rfl⟩ := expansion d.val d.property m ne
    exact ⟨q,hq,correction_support s d.val d.property⟩
  obtain ⟨m,c,init,good⟩ := common_initial a (fun d : {d : ℕ // 0<d} => R d.val) h
  exact ⟨m,c,init,fun d hd => good ⟨d,hd⟩⟩

end D7.Initial
