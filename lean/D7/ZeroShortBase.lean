import D7.ZeroShortLabels

/-!
# A short side and a longer branching side

The divided product for a single row is independent of that row.
Consequently the entire long factor is determined. The unique
branching record also fixes the direct terminals of the long side.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma child_count_pure {s : Trunk.Side} (hs : positive s = 0) :
    (children s).card = (zeroRows s).card := by
  rw [← Pure.child_pool hs,Multiset.card_map]

lemma same_row_count (m : Pure.Aligned s t u v) :
    (zeroRows s).card = (zeroRows u).card ∧ (zeroRows t).card = (zeroRows v).card := by
  rw [← zero_widths,← zero_widths u,← zero_widths t,← zero_widths v,m.leftW,m.rightW]
  exact ⟨rfl,rfl⟩

lemma opposite_direct (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : direct t = direct v := by
  have l : (children s).card = 1 := (child_count_pure m.a.2).trans hs
  have r : 2 ≤ (children t).card := by rw [child_count_pure m.b.2]; exact ht
  rcases State.branching_centres m.toMatch with ⟨_,a⟩|⟨a,_⟩
  · exact a.2 r
  have e := Pure.side_count m.b m.d m.rightW
  have k := a.1
  omega

lemma singleton_G {A B : Multiset Row} (h : A.card = 1) (k : B.card = 1) :
    RowRec.G RowRec.labels A = RowRec.G RowRec.labels B := by
  obtain ⟨c,rfl⟩ := Multiset.card_eq_one.mp h
  obtain ⟨d,rfl⟩ := Multiset.card_eq_one.mp k
  apply (RowRec.G_iff _ _ _).mpr
  refine ⟨RowRec.form RowRec.labels c - RowRec.form RowRec.labels d,?_⟩
  simp [RowRec.full,RowRec.product]

lemma opposite_G (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1) :
    RowRec.G RowRec.labels (zeroRows t) = RowRec.G RowRec.labels (zeroRows v) := by
  have h := Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1
  have hu := (same_row_count m).1.symm.trans hs
  rw [← singleton_G hs hu] at h
  exact mul_left_cancel₀ (RowRec.G_nonzero (by omega : 0 < (zeroRows s).card)) h

lemma opposite_sum (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : (zeroRows t).sum = (zeroRows v).sum :=
  Lock.sum_of_G (same_row_count m).2 ht (opposite_G m hs)

lemma short_sum (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) :
    direct s + (zeroRows s).sum = direct u + (zeroRows u).sum := by
  have e := pure_aggregate formalZ m (fun _ => 1)
  rw [opposite_direct m hs ht,constant_weight,constant_weight,constant_weight,
    constant_weight,opposite_sum m hs ht] at e
  simp only [one_mul,add_left_inj] at e
  apply label_injective
  rw [label_sum_add,label_sum_add]
  exact e

lemma short_sizes {p : ℕ} {c : Row} (h : zeroRows s = {c}) (hc : c.card=p) :
    widths s = {p} := by simp [widths,h,hc]

structure ShortData (s t u v : Trunk.Side) (c d : Row) : Prop where
  left : zeroRows s = {c}
  right : zeroRows u = {d}
  equal : c.card = d.card
  long : direct t = direct v
  sum : direct s + c = direct u + d

lemma short_data (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : ∃ c d, ShortData s t u v c d := by
  obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp hs
  obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp ((same_row_count m).1.symm.trans hs)
  have k := m.leftW
  rw [short_sizes hc rfl,short_sizes hd rfl,Multiset.singleton_inj] at k
  refine ⟨c,d,hc,hd,k,opposite_direct m hs ht,?_⟩
  simpa [hc,hd] using short_sum m hs ht

end D7.Zero
