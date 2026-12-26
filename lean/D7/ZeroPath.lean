import D7.ZeroShort

/-!
# Ordering four positive weights on a path

Only the linear coefficient in g is needed. After the singletons and
the full path are subtracted, its largest exponent identifies a smallest
endpoint. Among the six permutations of the remaining entries the two
three-cycles reduce to a transposition by one coefficient comparison.
-/

noncomputable section
open Polynomial
namespace D7.Zero

def intervals (a b c d : ℕ) : R :=
  X^(a+b) + X^(b+c) + X^(c+d) - X^(a+b+c) - X^(b+c+d)

def pathWeights (a b c d : ℕ) : Weights := a ::ₘ b ::ₘ c ::ₘ {d}

def atoms (M : Weights) : R := (M.map fun n => X^n).sum

lemma path_coeff (a b c d : ℕ) :
    (double b c {a} {d}).coeff 1 =
    atoms (pathWeights a b c d) - intervals a b c d - X^(a+b+c+d) := by
  have p : (factor a * factor d).coeff 1 = X^a + X^d := by
    rw [factor, add_mul, one_mul, mul_assoc, coeff_add, coeff_X_mul, coeff_C_mul,
        factor, coeff_add, coeff_X_mul]
    rw [coeff_C_zero, coeff_one]
    simp [add_comm]
  rw [double, P_singleton, P_singleton, coeff_add, p, coeff_X_mul,
      coeff_zero_eq_eval_zero]
  simp [atoms, pathWeights, intervals, factor, head, pow_add]
  ring

lemma path_data {a b c d e f k l : ℕ}
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    a+b+c+d = e+f+k+l ∧ intervals a b c d = intervals e f k l := by
  have sum : a+b+c+d = e+f+k+l := by
    simpa [pathWeights,add_assoc] using congrArg Multiset.sum pool
  have he := congrArg (fun z : B => z.coeff 1) h
  rw [path_coeff, path_coeff, pool, sum] at he
  exact ⟨sum, sub_right_inj.mp (sub_left_inj.mp he)⟩

lemma smallest_end {a b c d e f k l : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f) (hk : 0 < k)
    (had : a ≤ d) (hel : e ≤ l)
    (sum : a+b+c+d = e+f+k+l) (h : intervals a b c d = intervals e f k l) :
    e ≤ a := by
  by_contra! hne
  have t := congrArg (fun z : R => z.coeff (b+c+d)) h
  simp only [intervals, coeff_sub, coeff_add, coeff_X_pow,
    ite_eq_right (by omega : b+c+d ≠ a+b), ite_eq_right (by omega : b+c+d ≠ b+c),
    ite_eq_right (by omega : b+c+d ≠ c+d), ite_eq_right (by omega : b+c+d ≠ e+f),
    ite_eq_right (by omega : b+c+d ≠ f+k), ite_eq_right (by omega : b+c+d ≠ k+l),
    ite_eq_right (by omega : b+c+d ≠ e+f+k), ite_eq_right (by omega : b+c+d ≠ f+k+l),
    ite_true] at t
  split at t <;> norm_num at t

lemma one_sub_power_ne {p : ℕ} (hp : 0 < p) : 1 - (X : R)^p ≠ 0 := by
  intro h
  have e : (X : R)^0 = X^p := by rw [pow_zero]; exact sub_eq_zero.mp h
  exact hp.ne (power_inj e)

lemma tail_swap {a b c d : ℕ} (ha : 0 < a)
    (h : intervals a b c d = intervals a b d c) : c = d := by
  have e : (X^c - (X:R)^d) * (X^b * (1-X^a)) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact power_inj (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (one_sub_power_ne ha))))

lemma middle_swap {a b c d : ℕ}
    (h : intervals a b c d = intervals a c b d) : b = c ∨ a = d := by
  have e : (X^b - (X:R)^c) * (X^a-X^d) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact (mul_eq_zero.mp e).imp (fun h => power_inj (sub_eq_zero.mp h))
    (fun h => power_inj (sub_eq_zero.mp h))

lemma outer_swap {a b c d : ℕ} (hc : 0 < c)
    (h : intervals a b c d = intervals a d c b) : b = d := by
  have e : (X^b - (X:R)^d) * (X^a * (1-X^c)) = 0 := by
    simp only [intervals, pow_add] at h
    linear_combination h
  exact power_inj (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (one_sub_power_ne hc))))

lemma cycle_entry {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : intervals a b c d = intervals a c d b) : b = d := by
  have e : (X:R)^(a+b) + X^(b+c) + X^(a+c+d) = X^(a+c) + X^(b+d) + X^(a+b+c) := by
    simp only [intervals, pow_add] at h
    simp only [pow_add]
    linear_combination h
  by_contra hne
  have t := congrArg (fun z : R => z.coeff (a+b+c)) e
  simp only [coeff_add, coeff_X_pow, ite_true, ite_eq_right (by omega : a+b+c ≠ a+b),
    ite_eq_right (by omega : a+b+c ≠ b+c), ite_eq_right (by omega : a+b+c ≠ a+c+d)] at t
  split_ifs at t <;> norm_num at t

lemma pair_order {b c f k : ℕ} (h : b ::ₘ ({c} : Weights) = f ::ₘ {k}) :
    (b=f ∧ c=k) ∨ (b=k ∧ c=f) := by
  have m : b ∈ f ::ₘ ({k} : Weights) := h ▸ Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩
  rw [← Multiset.cons_zero b, Multiset.cons_swap f b] at h
  exact .inr ⟨rfl,Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp h)⟩

lemma path_orders {b c d f k l : ℕ}
    (pool : b ::ₘ c ::ₘ ({d} : Weights) = f ::ₘ k ::ₘ {l}) :
    (b=f ∧ c=k ∧ d=l) ∨ (b=f ∧ c=l ∧ d=k) ∨
    (c=f ∧ b=k ∧ d=l) ∨ (c=f ∧ b=l ∧ d=k) ∨
    (d=f ∧ b=k ∧ c=l) ∨ (d=f ∧ b=l ∧ c=k) := by
  have m : f ∈ b ::ₘ c ::ₘ ({d} : Weights) := by rw [pool]; exact Multiset.mem_cons_self _ _
  rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inl ⟨rfl,h⟩
    · exact .inr (.inl ⟨rfl,h⟩)
  · rw [Multiset.cons_swap] at pool
    rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inr (.inr (.inl ⟨rfl,h⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl,h⟩)))
  · have swap : b ::ₘ c ::ₘ ({f} : Weights) = f ::ₘ b ::ₘ {c} := by
      rw [← Multiset.cons_zero f, Multiset.cons_swap c f, Multiset.cons_swap b f]
      rfl
    rw [swap] at pool
    rcases pair_order ((Multiset.cons_inj_right _).mp pool) with h|h
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,h⟩))))

def SamePath (a b c d e f k l : ℕ) : Prop :=
  (a=e ∧ b=f ∧ c=k ∧ d=l) ∨ (a=l ∧ b=k ∧ c=f ∧ d=e)

lemma same_start {a b c d f k l : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (pool : pathWeights a b c d = pathWeights a f k l)
    (h : intervals a b c d = intervals a f k l) : SamePath a b c d a f k l := by
  unfold SamePath
  rcases path_orders ((Multiset.cons_inj_right a).mp pool) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl ⟨rfl,rfl,rfl,rfl⟩
  · have := tail_swap ha h
    omega
  · have := middle_swap h
    omega
  · have e := cycle_entry ha hc h
    subst d
    have := middle_swap h
    omega
  · have e := cycle_entry ha hb h.symm
    subst d
    have := middle_swap h
    omega
  · have := outer_swap hc h
    omega

lemma path_oriented {a b c d e f k l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : 0 < f) (hk : 0 < k) (hl : 0 < l)
    (had : a ≤ d) (hel : e ≤ l)
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    SamePath a b c d e f k l := by
  obtain ⟨sum,eq⟩ := path_data pool h
  have he := le_antisymm (smallest_end hb hc hd hf hk had hel sum eq)
    (smallest_end hf hk hl hb hc hel had sum.symm eq.symm)
  subst e
  exact same_start ha hb hc pool eq

lemma path_reverse (a b c d : ℕ) : pathWeights d c b a = pathWeights a b c d := by
  simp only [pathWeights, ← Multiset.singleton_add]
  ac_rfl

/-- Reconstruction of the weights in order, modulo reversal. -/
theorem path_recover {a b c d e f k l : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) (hk : 0 < k) (hl : 0 < l)
    (pool : pathWeights a b c d = pathWeights e f k l)
    (h : double b c {a} {d} = double f k {e} {l}) :
    SamePath a b c d e f k l := by
  rcases le_total a d with ad|da <;> rcases le_total e l with el|le
  · exact path_oriented ha hb hc hd hf hk hl ad el pool h
  · rw [← path_reverse e] at pool
    rw [double_swap f] at h
    have eq := path_oriented ha hb hc hd hk hf he ad le pool h
    unfold SamePath at *
    omega
  · rw [← path_reverse a] at pool
    rw [double_swap b] at h
    have eq := path_oriented hd hc hb ha hf hk hl da el pool h
    unfold SamePath at *
    omega
  · rw [← path_reverse a, ← path_reverse e] at pool
    rw [double_swap b, double_swap f] at h
    have eq := path_oriented hd hc hb ha hk hf he da le pool h
    unfold SamePath at *
    omega

end D7.Zero
