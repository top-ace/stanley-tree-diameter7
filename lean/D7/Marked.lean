import D7.Levels

/-!
# Common initial term for the actual marked partition sum

Inputs are homogeneous rational coefficient tables on positive labels.
The proof proceeds by the largest newly allowed numerator index. It
requires neither the grouped coefficient formula nor a hypothesis on
the support of the output. The finite set of shifts in the last
statement can have arbitrary cardinality and arbitrarily large entries.
-/

noncomputable section
open scoped Classical
namespace D7.Cutoff
open Initial SeriesOps

variable {j : ℕ} (T : Table j)

theorem changed_level {d : ℕ} (hd : 0<d) (N : ℕ) {v : Mon}
    (ne : MvPowerSeries.coeff v (layer T d (N+1)) ≠ MvPowerSeries.coeff v (layer T d N)) :
    ∃ p ∈ (collect T).terms, toLex (barrier j p) < toLex v := by
  have diff := sub_ne_zero.mpr ne
  rw [←map_sub,layer_sub,map_sum] at diff
  obtain ⟨h,hh,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero diff
  have hg : h<N+1 := by
    by_contra! hle
    have hz : op (increment j h d N) (T.poly h) = 0 := by
      rw [apply_op]
      apply Finset.sum_eq_zero
      intro n _
      rw [increment,low h hd hle,low h hd (Nat.le_of_succ_le hle),sub_self,mul_zero]
    rw [hz,map_zero] at hn
    exact hn rfl
  obtain ⟨m,hm,lt⟩ := changed (j:=j) (increment j h d N) hg
    (ignore_increment (T.pos _ hh) d N) (div_increment (T.pos _ hh) d N) _ hn
  exact ⟨(h,m),Finset.mem_biUnion.mpr
    ⟨h,hh,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩,lt⟩

lemma early {v : Mon} (e : ∀ p ∈ (collect T).terms,
    toLex v < toLex (barrier j p)) {d : ℕ} (hd : 0<d) (N : ℕ) :
    MvPowerSeries.coeff v (layer T d N) = base (collect T) v := by
  induction N with
  | zero =>
    rw [layer_zero T hd]
    rfl
  | succ n ih =>
    rw [←ih]
    by_contra ne
    obtain ⟨p,mem,lt⟩ := changed_level T hd n ne
    exact (e p mem).not_gt lt

/-- The first monomial and its scalar are independent of every positive
shift, including at ordinary length zero. -/
theorem common_partition_term (ht : valid T) :
    ∃ m c, InitialTerm (base (collect T)) m c ∧
      ∀ d, 0<d → InitialTerm (partitionSum T d) m c := by
  obtain ⟨m,c,H,small⟩ := base_initial (collect T)
  refine ⟨m,c,H,?_⟩
  intro d hd
  obtain ⟨N,e⟩ := eventually T ht d
  rw [←e]
  exact ⟨(early T small hd N).trans H.1,H.2.1,
    fun v hv => (early T (fun p hp => hv.trans (small p hp)) hd N).trans (H.2.2 v hv)⟩

theorem shift_nonzero (ht : valid T) (d : ℕ) (hd : 0<d) : partitionSum T d ≠ 0 := by
  obtain ⟨m,c,_,h⟩ := common_partition_term T ht
  intro he
  have hc := at_coeff (h d hd)
  rw [he,map_zero] at hc
  exact (h d hd).2.1 hc.symm

/-- Noncancellation with simultaneous-translation invariance and
distinct homogeneous degrees, as in the comparison of equal reciprocal
sums. The finite set s is the support of the multiplier family. -/
theorem combined_partitions (ht : valid T) {t : ℚ} (hx : t≠1)
    {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0<d)
    (f : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hf : ∀ d ∈ s, f d ≠ 0 ∧ Invariant (f d) ∧ (f d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (f d) ratio * bracket (partitionSum T) t d ≠ 0 := by
  obtain ⟨_,_,_,h⟩ := common_partition_term T ht
  exact combine hx h hs hpos f r hd hf

end D7.Cutoff
