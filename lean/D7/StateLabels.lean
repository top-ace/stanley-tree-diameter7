import D7.Allocation

/-!
# Types after deleting all leaves

The root of a side has a distinguished parent across the middle edge.
Its two labels count, respectively, non-leaf and leaf children. A
nonempty side makes the root a non-leaf in the original tree.
-/

noncomputable section
namespace D7.State
open D7.Edges

def arity : (n : ℕ) → Shape n → ℕ
  | 0, _ => 0
  | n+1, x => (x : Multiset (Shape n)).card

def label {n : ℕ} (s : Multiset (Shape n)) : ℕ × ℕ :=
  ((s.filter fun x => arity n x ≠ 0).card, (s.filter fun x => arity n x = 0).card)

def below : (n : ℕ) → Shape n → Multiset (ℕ × ℕ)
  | 0, _ => 0
  | n+1, x =>
    let s : Multiset (Shape n) := x
    if s.card = 0 then 0 else label s ::ₘ (s.map (below n)).sum

def types {n : ℕ} (s : Multiset (Shape n)) : Multiset (ℕ × ℕ) :=
  label s ::ₘ (s.map (below n)).sum

def leaves {n : ℕ} (s : Multiset (Shape n)) : ℕ :=
  ((types s).map Prod.snd).sum

lemma label_size {n : ℕ} (s : Multiset (Shape n)) :
    (label s).1 + (label s).2 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [label]
  | cons x s ih =>
    by_cases h : arity n x = 0 <;> simp [label,h] at * <;> omega

lemma labels_sum {n : ℕ} {s : Multiset (Shape n)} {p : ℕ × ℕ}
    (hp : p ∈ (s.map (below n)).sum) : ∃ x ∈ s, p ∈ below n x := by
  induction s using Multiset.induction_on with
  | empty => simp at hp
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.mem_add] at hp
    rcases hp with h|h
    · exact ⟨x,Multiset.mem_cons_self _ _,h⟩
    obtain ⟨y,hy,hp⟩ := ih h
    exact ⟨y,Multiset.mem_cons_of_mem hy,hp⟩

lemma below_pos (n : ℕ) (x : Shape n) {p : ℕ × ℕ}
    (hp : p ∈ below n x) : 0 < p.1 + p.2 := by
  induction n with
  | zero => simp [below] at hp
  | succ n ih =>
    change Multiset (Shape n) at x
    by_cases h : x.card = 0
    · simp [below,h] at hp
    simp only [below,h,ite_false,Multiset.mem_cons] at hp
    rcases hp with rfl|hp
    · rw [label_size]; exact Nat.pos_of_ne_zero h
    obtain ⟨y,_,hy⟩ := labels_sum hp
    exact ih y hy

lemma types_pos {n : ℕ} {s : Multiset (Shape n)} (hs : s ≠ 0)
    {p : ℕ × ℕ} (hp : p ∈ types s) : 0 < p.1 + p.2 := by
  rw [types,Multiset.mem_cons] at hp
  rcases hp with rfl|hp
  · rw [label_size]; exact Multiset.card_pos.mpr hs
  obtain ⟨y,_,hy⟩ := labels_sum hp
  exact below_pos _ y hy

def leafCost (n : ℕ) (x : Shape n) : ℕ :=
  (if arity n x = 0 then 1 else 0) + ((below n x).map Prod.snd).sum

lemma leafCost_sum {n : ℕ} (s : Multiset (Shape n)) :
    (s.map (leafCost n)).sum = leaves s := by
  simp only [leaves,types,Multiset.map_cons,Multiset.sum_cons]
  induction s using Multiset.induction_on with
  | empty => simp [label]
  | cons x s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      Multiset.map_add,Multiset.sum_add]
    by_cases h : arity n x = 0 <;> simp [leafCost,label,h] <;> omega

lemma leafCost_succ {n : ℕ} {s : Multiset (Shape n)} (hs : s.card ≠ 0) :
    leafCost (n+1) s = leaves s := by
  simp [leafCost,arity,below,hs,leaves,types]

end D7.State

