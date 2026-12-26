import D7.ProfileCounts

/-!
# Exhaustion of the low-order multiplicity profiles

The cases are deduced for lists of arbitrary length. The list xs is
unordered up to permutation. A spare B position may have the special
size p, another active size, or a new size.
-/

namespace D7.Profiles

variable {m a b g r w : ℕ} {xs : List ℕ}

theorem second_three (c : Feasible 2 3 3 a b g r w xs) :
    (a=3 ∧ g=0 ∧ r=1 ∧ ((xs=[3] ∧ b+w≤1) ∨ (xs=[4] ∧ b+w=0))) ∨
    (2≤a ∧ a≤3 ∧ b=2 ∧ g=1 ∧ r=0 ∧ w=0 ∧ xs=[3,3]) := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  by_cases hr : r=0
  · right
    have n : xs.length=2 := by omega
    have s : xs.sum=3*2 := by omega
    have e : xs=[3,3] := exact_sum ma n s
    exact ⟨by omega,by omega,by omega,by omega,hr,by omega,e⟩
  · left
    have n : xs.length=1 := by omega
    have s : xs.sum=3 ∨ xs.sum=4 := by omega
    refine ⟨by omega,by omega,by omega,?_⟩
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp n
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at s
    rcases s with rfl | rfl
    · exact Or.inl ⟨rfl,by simp_all; omega⟩
    · exact Or.inr ⟨rfl,by simp_all; omega⟩

theorem second_four (c : Feasible 2 3 4 a b g r w xs) :
    r=1 ∧ g=0 ∧
    ((a=4 ∧ xs=[3,3] ∧ b+w≤1) ∨
     ((a=3 ∨ a=4) ∧ b=0 ∧ w=0 ∧ xs.Perm [4,3])) := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  have n : xs.length=2 := by omega
  have s : xs.sum=6 ∨ xs.sum=7 := by omega
  refine ⟨by omega,by omega,?_⟩
  rcases s with s | s
  · have e : xs=[3,3] := exact_sum ma n s
    have count : xs.count 3 = 2 := by rw [e]; decide
    exact Or.inl ⟨by omega,e,by omega⟩
  · have e : xs.Perm [4,3] := extra_one (n:=1) ma n s
    exact Or.inr ⟨by omega,by omega,by omega,e⟩

theorem second_five (c : Feasible 2 3 5 a b g r w xs) :
    r=1 ∧ g=0 ∧ (a=4 ∨ a=5) ∧ b=0 ∧ w=0 ∧ xs.Perm [4,3,3] := by
  have lo := sum_lower c.minimum
  have tr := count_triples c.minimum
  have ma := c.minimum
  have k := c.triples rfl
  have t := c.tripleA rfl
  cases c
  have n : xs.length=3 := by omega
  have s : xs.sum=10 := by omega
  have e : xs.Perm [4,3,3] := extra_one (n:=2) ma n s
  exact ⟨by omega,by omega,by omega,by omega,by omega,e⟩

/-- At order three the uniform-side test always applies. -/
theorem third (c : Feasible 3 5 m a b g r w xs) (hm : m≤5) :
    a=m ∧ (m=4 ∨ m=5) := by
  have lo := sum_lower c.minimum
  cases c
  omega

/-- The first alternative is eliminated by the two-radii test.
The second admits successive derivatives at a common size.
The last is the sextic square case. -/
theorem fourth (c : Feasible 4 6 m a b g r w xs) (hm : m≤7) :
    (a=m ∧ (m=5 ∨ m=6 ∨ m=7)) ∨
    (m=5 ∧ a=4 ∧ b≥4 ∧ xs.length≥2 ∧ xs.sum≥12) ∨
    (m=7 ∧ a=6 ∧ b=0 ∧ g=0 ∧ r=1 ∧ w=0 ∧ xs=[6,6,6]) := by
  have lo := sum_lower c.minimum
  have h := c.size
  have hl := c.left
  have hf := c.fits
  have hcost := c.cost
  have hpos := c.positions
  have hr := c.numerator
  have hg := c.activity
  have hb : 4*g ≤ b := by
    by_cases he : g=1
    · have := c.activeB he
      omega
    · omega
  by_cases eq : a=m
  · exact Or.inl ⟨eq,by omega⟩
  right
  by_cases small : m=5
  · left
    have he : r=0 := by
      by_contra hne
      have := c.prefixA (by omega)
      omega
    have := c.activeB (c.cancel he)
    omega
  right
  have step : xs.length=m-4 ∧ r=1 := by omega
  have ha := c.prefixA step.2
  have hv := c.last (by omega) (by omega)
  have hg0 : g=0 := by
    by_contra hne
    have := c.prefixB step.2 (by omega)
    omega
  have hk := c.few step.2 hg0 hv
  have E : m=7 ∧ a=6 ∧ b=0 ∧ w=0 ∧ xs.length=3 ∧ xs.sum=18 := by omega
  exact ⟨E.1,E.2.1,E.2.2.1,hg0,step.2,E.2.2.2.1,
    exact_sum c.minimum E.2.2.2.2.1 E.2.2.2.2.2⟩

end D7.Profiles
