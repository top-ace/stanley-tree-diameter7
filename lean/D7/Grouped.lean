import D7.Weighted

/-!
# Marked block corrections as products of formal power series

Each summand has a forced monomial divisor. Its ordinary exponents
come from the differentiated input, and each selected numerator
contributes a variable at the shifted index. Additional factors are
unrestricted. This proves the comparison directly in the power series
ring, even when some of the shifted indices coincide.
-/

noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

def mon (u : Mon) : PS := MvPowerSeries.monomial u 1

lemma mon_sum {I : Type} (s : Finset I) (f : I → Mon) :
    mon (∑ i ∈ s, f i) = ∏ i ∈ s, mon (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mon,monomial_zero_eq_C]
  | @insert a s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,←ih]
    simp [mon,monomial_mul_monomial]

lemma numerator (i : ℕ) : y i ∣ Y i-1 := by
  have e : (1+y i)*Y i = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [y])
  exact ⟨-Y i,by linear_combination e⟩

lemma forced {p : PS} {u v : Mon} (h : mon u ∣ p) (hv : MvPowerSeries.coeff v p ≠ 0) :
    toLex u ≤ toLex v := by
  obtain ⟨q,rfl⟩ := h
  apply Finsupp.toLex_monotone
  by_contra he
  rw [mon,coeff_monomial_mul,ite_eq_right he] at hv
  exact hv rfl

/-- A list of selected block types. Each block is indexed by its ordinary
multiplicity vector. The mark may be absent or in exactly one block. -/
structure Pattern (p : Entry) where
  r : ℕ
  q : ℕ
  positive : 0 < r
  bound : r ≤ q
  root : 0 < p.1
  labels : Fin r → Mon
  mark : Option (Fin r)
  nonempty : ∀ b, mark=some b ∨ ∃ i : ℕ, 0 < i ∧ expAt (labels b) i ≠ 0

variable {j : ℕ} {p : Entry} (b : Pattern p)

def minimal : Blocks p where
  r := b.r
  hr := b.positive
  root := b.root
  labels := b.labels
  mark := b.mark
  nonempty := b.nonempty
  restored := 0
  bound := fun _ => Nat.zero_le _
  rootPower := 0
  powers := fun _ => 1
  positive := fun _ => by decide

def vector := ∑ i, b.labels i

def factors (d : ℕ) : PS := mon (p.2-vector b) * ∏ i, (Y (index (minimal b) d i)-1)

lemma forced_blocks (d : ℕ) : mon (corrected (minimal b) d) ∣ factors b d := by
  have eq : corrected (minimal b) d =
      (p.2-vector b) + ∑ i, Finsupp.single (toDual (index (minimal b) d i)) 1 := by
    simp [corrected,minimal,vector]
    rfl
  rw [eq,show ∀ x z, mon (x+z) = mon x * mon z by
    intros; simp [mon,monomial_mul_monomial],mon_sum]
  apply mul_dvd_mul (dvd_refl _)
  apply Finset.prod_dvd_prod_of_dvd
  exact fun i _ => numerator _

theorem strict (d : ℕ) (hd : 0<d) (multiplier : PS) {v : Mon}
    (h : MvPowerSeries.coeff v (factors b d * multiplier) ≠ 0) :
    toLex (barrier j p) < toLex v :=
  (produced_later j (correction_support (minimal b) d hd)).trans_le
    (forced (dvd_mul_of_dvd_left (forced_blocks b d) _) h)

/-- The selected-block coefficient and the derivative of a monomial.
Multiplicities greater than those present give a zero falling factorial. -/
def scale (a : Input j) : ℚ :=
  let g := vector b
  let free := j+1-Finsupp.degree g-Partitions.markCount b.mark
  a.coef p * mu b.q * (Nat.stirlingSecond free (b.q-b.r) : ℚ) *
    (∏ i ∈ g.support, ((p.2 i).descFactorial (g i) : ℚ)) /
    (b.r.factorial * ∏ k, ∏ i ∈ (b.labels k).support, ((b.labels k i).factorial : ℚ))

def restore (a : Input j) : PS :=
  C (scale b a) * (1+y p.1)^b.q * ∏ i ∈ (vector b).support, (1+X i)^vector b i

variable (a : Input j) (S : (p : Entry) → Finset (Pattern p))

def basic : PS := base a

def transform (d : ℕ) : PS :=
  basic a + ∑ v ∈ a.terms, ∑ k ∈ S v, factors k d * restore k a

/-- Any finite choice of the numerator corrections in the grouped
formula is allowed. There is no assumption on their series supports. -/
theorem grouped :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ d, 0<d → InitialTerm (transform a S d) m c := by
  obtain ⟨m,c,h,small⟩ := base_initial a
  have eq (d : ℕ) (hd : 0<d) (v : Mon) (hv : toLex v ≤ toLex m) :
      MvPowerSeries.coeff v (transform a S d) = base a v := by
    rw [transform,map_add,map_sum]
    have hz (u : Entry) (hu : u ∈ a.terms) :
        MvPowerSeries.coeff v (∑ k ∈ S u, factors k d * restore k a) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro k _
      by_contra ne
      exact (not_lt_of_ge hv) ((small u hu).trans (strict k d hd (restore k a) ne))
    rw [Finset.sum_eq_zero hz,add_zero]
    rfl
  exact ⟨m,c,h,fun d hd => ⟨(eq d hd m le_rfl).trans h.1,h.2.1,
    fun v hv => (eq d hd v hv.le).trans (h.2.2 v hv)⟩⟩

theorem grouped_sum {t : ℚ} (ht : t≠1) {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ d ∈ s, 0<d) (f : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hf : ∀ d ∈ s, f d ≠ 0 ∧ Invariant (f d) ∧ (f d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (f d) ratio * bracket (transform a S) t d ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := grouped a S
  exact combine ht h hs hpos f r hd hf

end D7.SeriesOps
