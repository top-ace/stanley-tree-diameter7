import D7.PeelOrient

/-!
# Extracting individual positive components

A tree table of order n has its variable xₙ exactly once, with coefficient
one. Subtracting that tree polynomial from xₙ kills its factor, fixes
smaller factors and subtracts the same polynomial from every factor of
order n. Applying this substitution at the maximum order in either
product and cancelling one matched occurrence proves uniqueness.
-/

noncomputable section
namespace D7.Zero
open D7.Cuts D7.Trunk

def removeTop (k : ℕ) (z : PolyU) : PolyU →+* PolyU :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    if i=k then MvPolynomial.X i - z else MvPolynomial.X i

lemma fix_closed {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (Power.term x.closed) = Power.term x.closed := by
  rw [Power.term,map_multiset_prod,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro i hi
  simp [removeTop,(closed_index h hn i hi).ne]

lemma change_record {x : Record} {n k : ℕ} (h : Fits n x) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (Power.term (close x)) =
      Power.term (close x) + (if n=k then -z else 0) * MvPolynomial.C (fullMark x) := by
  have hc : Power.term (close x) = MvPolynomial.X (x.extra+1) * Power.term x.closed := by
    simp [Power.term,close]
  rw [hc,map_mul,fix_closed h hn]
  have he := h.1
  by_cases hx : x.closed = 0
  · rw [hx,Multiset.sum_zero,add_zero] at he
    by_cases eq : n=k <;> simp [removeTop,fullMark,hx,he,eq,Power.term,sub_eq_add_neg]
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hx
  have hi' := h.2 i hi
  have le := Multiset.le_sum_of_mem hi
  have ne : x.extra+1 ≠ k := by omega
  simp [removeTop,fullMark,hx,ne]

lemma sum_table (s : Table) : U s = (s.map fun x => Power.term (close x)).sum := by
  simp [U, Power.encode, data, Function.comp_def]

theorem change_tree {s : Table} {n k : ℕ} (h : TreeSize n s) (hn : n ≤ k) (z : PolyU) :
    removeTop k z (U s) = U s + if n=k then -z else 0 := by
  rw [sum_table,map_list_sum,List.map_map]
  have he : s.map (removeTop k z ∘ fun x => Power.term (close x)) =
      s.map fun x => Power.term (close x) +
        (if n=k then -z else 0) * MvPolynomial.C (fullMark x) :=
    List.map_congr_left fun x hx => change_record (h.fits x hx) hn z
  rw [he,List.sum_map_add,List.sum_map_mul_left]
  have hm : (s.map fun x => (MvPolynomial.C (fullMark x) : PolyU)).sum = 1 := by
    have e := congrArg (MvPolynomial.C : ℤ →+* PolyU) h.full
    rw [map_list_sum,List.map_map,map_one] at e
    exact e
  rw [hm,mul_one]

structure Component where
  order : ℕ
  table : Table
  spec : TreeSize order table

def componentPoly (c : Component) := U c.table
def componentData (c : Component) := (c.order,componentPoly c)
def componentProduct (M : Multiset Component) := (M.map componentPoly).prod

lemma component_ne (c : Component) : componentPoly c ≠ 0 := by
  intro hc
  have u := unit_size c.spec
  rw [componentPoly] at hc
  rw [hc,map_zero] at u
  exact pow_ne_zero _ (by norm_num : (2:ℤ) ≠ 0) u.symm

lemma kill_top (a : Component) : removeTop a.order (componentPoly a) (componentPoly a) = 0 := by
  rw [componentPoly, change_tree a.spec le_rfl, ite_eq_left rfl, add_neg_cancel]

lemma match_top {a : Component} {M N : Multiset Component}
    (hm : ∀ c ∈ N, c.order ≤ a.order)
    (eq : componentProduct (a ::ₘ M) = componentProduct N) :
    ∃ b ∈ N, componentData b = componentData a := by
  have he := congrArg (removeTop a.order (componentPoly a)) eq
  rw [componentProduct,Multiset.map_cons,Multiset.prod_cons,map_mul,kill_top,zero_mul,
    componentProduct,map_multiset_prod,Multiset.map_map] at he
  obtain ⟨b,hb,h⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he.symm)
  change removeTop a.order (componentPoly a) (U b.table) = 0 at h
  rw [change_tree b.spec (hm b hb)] at h
  by_cases hn : b.order = a.order
  · rw [ite_eq_left hn, ← sub_eq_add_neg] at h
    exact ⟨b,hb,Prod.ext hn (sub_eq_zero.mp h)⟩
  rw [ite_eq_right hn,add_zero] at h
  exact (component_ne b h).elim

lemma split_step {n : ℕ} (ih : ∀ M N : Multiset Component, M.card + N.card ≤ n →
    componentProduct M = componentProduct N → M.map componentData = N.map componentData)
    {M N : Multiset Component} {a : Component} (ha : a ∈ M)
    (hm : ∀ b ∈ N, b.order ≤ a.order) (hc : M.card + N.card ≤ n+1)
    (eq : componentProduct M = componentProduct N) : M.map componentData = N.map componentData := by
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨b,hb,e⟩ := match_top hm eq
  obtain ⟨N,rfl⟩ := Multiset.exists_cons_of_mem hb
  have hp : componentPoly b = componentPoly a := congrArg Prod.snd e
  rw [componentProduct,componentProduct,Multiset.map_cons,Multiset.map_cons,
    Multiset.prod_cons,Multiset.prod_cons,hp] at eq
  rw [Multiset.card_cons,Multiset.card_cons] at hc
  have hf := ih M N (by omega) (mul_left_cancel₀ (component_ne a) eq)
  rw [Multiset.map_cons,Multiset.map_cons,hf,e]

theorem split_products {M N : Multiset Component}
    (eq : componentProduct M = componentProduct N) : M.map componentData = N.map componentData := by
  suffices h : ∀ n, ∀ S T : Multiset Component, S.card + T.card ≤ n →
      componentProduct S = componentProduct T → S.map componentData = T.map componentData from
    h _ M N le_rfl eq
  intro n
  induction n with
  | zero =>
    intro S T hc _
    have hs : S = 0 := Multiset.card_eq_zero.mp (by omega)
    have ht : T = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hs,ht]
  | succ n ih =>
    intro S T hc h
    by_cases hz : S+T=0
    · have e := congrArg Multiset.card hz
      rw [Multiset.card_add,Multiset.card_zero,Nat.add_eq_zero_iff] at e
      rw [Multiset.card_eq_zero.mp e.1,Multiset.card_eq_zero.mp e.2]
    obtain ⟨a,ha,hm⟩ := Multiset.exists_max_image Component.order hz
    rcases Multiset.mem_add.mp ha with ha|ha
    · exact split_step ih ha (fun b hb => hm b (Multiset.mem_add.mpr (.inr hb))) hc h
    exact (split_step ih ha (fun b hb => hm b (Multiset.mem_add.mpr (.inl hb))) (by omega) h.symm).symm

end D7.Zero
