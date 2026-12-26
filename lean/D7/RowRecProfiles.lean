import D7.RowRecSpare

/-!
# The exact remaining profiles

Both lists contain exactly the indicated sizes. There is no uncounted
common size in either case.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

variable {L : Multiset ℕ} {j l : ℕ} {f g c : ℕ → ℚ} {T : Poly}

lemma count_upper {S : Finset ℕ} (hs : ∀ p ∈ S, p ∈ L) :
    ∑ p ∈ S, L.count p ≤ L.card := by
  have he := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  exact (Finset.sum_le_sum_of_subset
    (show S ⊆ L.toFinset from fun p hp => Multiset.mem_toFinset.mpr (hs p hp))).trans he.le

lemma full_support {S : Finset ℕ} (hs : ∀ p ∈ S, p ∈ L)
    (h : ∑ p ∈ S, L.count p = L.card) : L.toFinset = S := by
  apply Finset.Subset.antisymm _ (fun p hp => Multiset.mem_toFinset.mpr (hs p hp))
  intro p hp
  by_contra he
  have hm := Multiset.mem_toFinset.mp hp
  have hu : ∀ q ∈ insert p S, q ∈ L := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · exact hm
    · exact hs _ h'
  have h' := count_upper hu
  rw [Finset.sum_insert he,h] at h'
  have hp' := Multiset.count_pos.mpr hm
  omega

def PairShape (L : Multiset ℕ) (j l : ℕ) (c : ℕ → ℚ) :=
  ∃ x y, x≠y ∧ active L c={x,y} ∧ L.toFinset={x,y} ∧
    L.count x=l ∧ L.count y=l ∧ j+1=l

def TripleShape (L : Multiset ℕ) (j l : ℕ) (c : ℕ → ℚ) :=
  ∃ x y z, x≠y ∧ x≠z ∧ y≠z ∧ active L c={x,y,z} ∧ L.toFinset={x,y,z} ∧
    L.count x=2 ∧ L.count y=2 ∧ L.count z=2 ∧ j=2 ∧ l=2

lemma Obstruction.pair_shape (e : Obstruction L j l f g c T) (len : L.card=j+l+1)
    (count : (active L c).card=2) : PairShape L j l c := by
  obtain ⟨x,y,hxy,ha⟩ := Finset.card_eq_two.mp count
  have hx : x ∈ active L c := by rw [ha]; simp
  have hy : y ∈ active L c := by rw [ha]; simp
  have h0 := e.nonzero_constant hxy ha
  have hxc := e.cost x hx
  have hyc := e.cost y hy
  have hx' := (active_mem.mp hx).1
  have hy' := (active_mem.mp hy).1
  have hc := active_counts L c
  rw [ha,Finset.sum_pair hxy] at hc
  have hl := e.at_least_two
  have he := e.no_spare hx' h0 (by omega)
  have hf := e.no_spare hy' h0 (by omega)
  have all : L.toFinset={x,y} := by
    rw [←ha]
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    intro p hp
    by_contra bad
    change p ∉ active L c at bad
    have hm := Multiset.mem_toFinset.mp hp
    have hj := e.no_small hm h0
    have hu : ∀ q ∈ insert p (active L c), q∈L := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|h
      · exact hm
      · exact (active_mem.mp h).1
    have h := count_upper hu
    rw [Finset.sum_insert bad,ha,Finset.sum_pair hxy] at h
    omega
  have h := Multiset.sum_count_eq_card (m:=L) (s:=L.toFinset)
    (fun _ => Multiset.mem_toFinset.mpr)
  rw [all,Finset.sum_pair hxy] at h
  exact ⟨x,y,hxy,ha,all,by omega,by omega,by omega⟩

lemma Obstruction.triple_shape (e : Obstruction L j l f g c T) (len : L.card=6)
    (hj : j=2) (hl : l=2) (count : (active L c).card=3) : TripleShape L j l c := by
  obtain ⟨x,y,z,hxy,hxz,hyz,ha⟩ := Finset.card_eq_three.mp count
  have hx := e.cost x (by rw [ha]; simp)
  have hy := e.cost y (by rw [ha]; simp)
  have hz := e.cost z (by rw [ha]; simp)
  have hc := active_counts L c
  have hu : x ∉ ({y,z} : Finset ℕ) := by simp [hxy,hxz]
  rw [ha,Finset.sum_insert hu,Finset.sum_pair hyz] at hc
  refine ⟨x,y,z,hxy,hxz,hyz,ha,?_,by omega,by omega,by omega,hj,hl⟩
  rw [←ha]
  apply full_support (fun _ h => (active_mem.mp h).1)
  rw [ha,Finset.sum_insert hu,Finset.sum_pair hyz]
  omega

theorem Obstruction.shape (e : Obstruction L j l f g c T) :
    PairShape L j l c ∨ TripleShape L j l c := by
  rcases e.cases with ⟨len,_,count⟩|⟨len,hj,hl,count⟩
  · exact Or.inl (e.pair_shape len count)
  · exact Or.inr (e.triple_shape len hj hl count)

end D7.RowRec
