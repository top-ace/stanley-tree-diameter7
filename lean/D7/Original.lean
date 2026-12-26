import D7.Realize

/-!
# The grouped formula before translating the original table

For each root choose a finite collection of ordered, nonempty selected
block types. The multiplicity weight in the uncollected expression
uses the falling factorial of each original label multiplicity. It
includes the unselected Stirling factor and both ordering corrections.
There is no restriction on collisions among block types or indices.
-/

noncomputable section
open scoped Classical
open MvPowerSeries
namespace D7.SeriesOps
open Initial

abbrev Scheme (h : ℕ) := Pattern (h,0)

variable {h j : ℕ}

def retag {m : Mon} (n : Mon) (b : Pattern (h,m)) : Pattern (h,n) :=
  ⟨b.r,b.q,b.positive,b.bound,b.root,b.labels,b.mark,b.nonempty⟩

lemma retag_injective {m : Mon} (n : Mon) :
    Function.Injective (retag (h:=h) (m:=m) n) := by
  intro a b eq
  exact congrArg (retag (h:=h) (m:=n) m) eq

def schemes (S : (h : ℕ) → Finset (Scheme h)) (p : Entry) : Finset (Pattern p) :=
  (S p.1).image (retag p.2)

def scalar (j : ℕ) (b : Scheme h) : ℚ :=
  let free := j+1-Finsupp.degree (vector b)-Partitions.markCount b.mark
  mu b.q * (Nat.stirlingSecond free (b.q-b.r) : ℚ) /
    (b.r.factorial * ∏ k, ∏ i ∈ (b.labels k).support, ((b.labels k i).factorial : ℚ))

def selected (j d : ℕ) (b : Scheme h) : PS :=
  C (scalar j b) * (1+y h)^b.q * ∏ i, (Y (index (minimal b) d i)-1)

variable (T : Table j) (S : (h : ℕ) → Finset (Scheme h))

lemma coefficient (b : Scheme h) (n : Mon) :
    scale (retag n b) (collect T) =
      (shift (T.poly h)).coeff n * falling n (vector b) * scalar j b := by
  change (shift (T.poly h)).coeff n * mu b.q *
    (Nat.stirlingSecond (j+1-Finsupp.degree (vector b)-Partitions.markCount b.mark)
      (b.q-b.r) : ℚ) * falling n (vector b) /
    (b.r.factorial * ∏ k, ∏ i ∈ (b.labels k).support, ((b.labels k i).factorial : ℚ)) = _
  rw [scalar]
  ring

lemma one_term (d : ℕ) (b : Scheme h) (n : Mon) :
    factors (retag n b) d * restore (retag n b) (collect T) =
      bs (vector b) *
        (C ((shift (T.poly h)).coeff n * falling n (vector b)) * mon (n-vector b)) *
        selected j d b := by
  rw [restore,coefficient,map_mul]
  change (mon (n-vector b) * ∏ i, (Y (index (minimal b) d i)-1)) *
    (C ((shift (T.poly h)).coeff n * falling n (vector b)) * C (scalar j b) *
      (1+y h)^b.q * bs (vector b)) = _
  rw [selected]
  ring

def original (d : ℕ) : PS :=
  ∑ h ∈ T.roots, ∑ n ∈ (T.poly h).support,
    C ((T.poly h).coeff n) * bs n *
      (cumulant j h + ∑ b ∈ S h, C (falling n (vector b)) * selected j d b)

lemma one_root (d h : ℕ) :
    (∑ n ∈ (shift (T.poly h)).support,
      ∑ k ∈ schemes S (h,n), factors k d * restore k (collect T)) =
    ∑ n ∈ (T.poly h).support, C ((T.poly h).coeff n) * bs n *
      ∑ b ∈ S h, C (falling n (vector b)) * selected j d b := by
  have e (n : Mon) :
      (∑ k ∈ schemes S (h,n), factors k d * restore k (collect T)) =
        ∑ b ∈ S h, factors (retag n b) d * restore (retag n b) (collect T) :=
    Finset.sum_image (retag_injective n).injOn
  simp_rw [e,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s:= (T.poly h).support)]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [one_term]
  rw [←Finset.sum_mul,←Finset.mul_sum,←derivative_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul]
  ring

theorem original_eq (d : ℕ) : original T S d = transform (collect T) (schemes S) d := by
  rw [original,transform,unmarked_table,collect_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [one_root,Finset.sum_mul,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => mul_add _ _ _)

theorem original_initial :
    ∃ m c, InitialTerm (base (collect T)) m c ∧
      ∀ d, 0<d → InitialTerm (original T S d) m c := by
  simp_rw [original_eq]
  exact from_table T (schemes S)

theorem original_sum {t : ℚ} (ht : t≠1) {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ d ∈ s, 0<d) (f : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hf : ∀ d ∈ s, f d ≠ 0 ∧ Invariant (f d) ∧ (f d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (f d) ratio * bracket (original T S) t d ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := original_initial T S
  exact combine ht h hs hpos f r hd hf

end D7.SeriesOps
