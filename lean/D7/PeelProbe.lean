import D7.PeelSize

/-!
# Reading the largest variable by changing one coordinate

All coordinates are one except for a single coordinate k, which is
raised to two. A tree of order n responds by exactly one at k = n
and has zero response for k > n. This avoids an assumption about
coefficients of products after terms have been collected.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def unitU : PolyU →+* ℤ := MvPolynomial.eval (fun _ => 1)
def raised (k : ℕ) : PolyU →+* ℤ := MvPolynomial.eval (fun i => if i = k then 2 else 1)

@[simp] lemma unit_x₁ : unitU x₁ = 1 := MvPolynomial.eval_X _

lemma raised_x₁ {k : ℕ} (h : 1 < k) : raised k x₁ = 1 := by
  simp [raised,x₁,h.ne]

lemma table_sum (f : PolyU →+* ℤ) (s : Table) :
    f (U s) = (s.map fun x => f (Power.term (close x))).sum := by
  simp [U, Power.encode, data, map_list_sum, Function.comp_def]

lemma unit_table (s : Table) : unitU (U s) = s.length := by
  rw [table_sum]
  have e (p : Part) : unitU (Power.term p) = 1 := by
    simp [unitU,Power.term,map_multiset_prod]
  simp [e,List.map_const']

lemma closed_index {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (i : ℕ)
    (hi : i ∈ x.closed) : i < k := by
  have hp := h.1
  have he := Multiset.le_sum_of_mem hi
  omega

lemma raised_closed {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) :
    raised k (Power.term x.closed) = 1 := by
  rw [Power.term,map_multiset_prod,Multiset.map_map]
  have eq : x.closed.map (raised k ∘ MvPolynomial.X) = x.closed.map (fun _ => (1:ℤ)) := by
    apply Multiset.map_congr rfl
    intro i hi
    simp [raised,(closed_index h hn i hi).ne]
  rw [eq,Multiset.prod_map_one]

lemma raised_record {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) :
    raised k (Power.term (close x)) = 1 + (if n=k then 1 else 0) * fullMark x := by
  have hc : Power.term (close x) = MvPolynomial.X (x.extra+1) * Power.term x.closed := by
    simp [Power.term,close]
  rw [hc,map_mul,raised_closed h hn,mul_one]
  have he := h.1
  by_cases hx : x.closed = 0
  · rw [hx,Multiset.sum_zero,add_zero] at he
    by_cases eq : n=k <;> norm_num [raised,fullMark,hx,he,eq]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hx
  have hi' := h.2 i hi
  have le := Multiset.le_sum_of_mem hi
  have ne : x.extra+1 ≠ k := by omega
  simp [raised,fullMark,hx,ne]

lemma raised_table {s : Table} {n k : ℕ} (h : TreeSize n s) (hn : n ≤ k) :
    raised k (U s) = unitU (U s) + if n=k then 1 else 0 := by
  rw [table_sum, unit_table]
  have e : s.map (fun x => raised k (Power.term (close x))) =
      s.map fun x => 1 + (if n=k then 1 else 0) * fullMark x :=
    List.map_congr_left fun x hx => raised_record (h.fits x hx) hn
  rw [e,List.sum_map_add,List.sum_map_mul_left,h.full,mul_one]
  simp [List.map_const']

lemma unit_size {s : Table} {n : ℕ} (h : TreeSize n s) : unitU (U s) = 2^(n-1) := by
  rw [unit_table,h.number]
  simp

def terminalCount (s : Trunk.Side) := ((posStars s).map Multiset.card).sum

lemma root_order (s : Trunk.Side) :
    rootOrder s = 1 + (posStars s).card + terminalCount s := by
  rw [rootOrder,terminalCount]
  have e (m : Limb) : (m.map starOrder).sum = m.card + (m.map Multiset.card).sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,starOrder,Multiset.card_cons,
        Multiset.map_cons,Multiset.sum_cons]
      omega
  rw [e,add_assoc]

lemma unit_without (s : Trunk.Side) : unitU (withoutRoot s) = 2^(terminalCount s) := by
  have e (m : Limb) :
      unitU ((m.map fun z : Trunk.Star => U (rooted 1 z)).prod) =
        2^((m.map Multiset.card).sum) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, ih, unit_size (tree_rooted_one z),
        Multiset.map_cons, Multiset.sum_cons, pow_add,starOrder]
      simp
  exact e _

lemma raised_without (s : Trunk.Side) {k : ℕ} (hk : rootOrder s ≤ k) :
    raised k (withoutRoot s) = unitU (withoutRoot s) := by
  rw [withoutRoot,map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro z hz
  have l := Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨z,hz,rfl⟩ :
    starOrder z ∈ (posStars s).map starOrder)
  have h : starOrder z < k := by unfold rootOrder at hk; omega
  exact (raised_table (tree_rooted_one z) h.le).trans (by rw [ite_eq_right h.ne,add_zero]; rfl)

end D7.Zero
