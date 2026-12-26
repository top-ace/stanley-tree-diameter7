import D7.RowRecThreeRows

/-!
# Size-two rows as edges, including loops

The neighbor multiset at i contains j once per edge {i,j}, with loops
counted twice. Its weighted sum is the polarized quadratic moment less
the contribution of the vertex itself.
-/

noncomputable section
namespace D7.RowRec

def neighbors (W : Side) (i : ℕ) : Row :=
  (W.map (fun c => c.count i • c.erase i)).sum

lemma neighbors_add (W U : Side) (i : ℕ) :
    neighbors (W+U) i=neighbors W i+neighbors U i := by simp [neighbors]

lemma neighbors_cons (c : Row) (W : Side) (i : ℕ) :
    neighbors (c ::ₘ W) i=c.count i • c.erase i+neighbors W i := by simp [neighbors]

lemma neighbor_symmetry (W : Side) (i j : ℕ) :
    (neighbors W i).count j=(neighbors W j).count i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors]
  | cons c W ih =>
    by_cases he : i=j
    · rw [he]
    · rw [neighbors_cons,neighbors_cons,Multiset.count_add,Multiset.count_add,
        Multiset.count_nsmul,Multiset.count_nsmul,Multiset.count_erase_of_ne he,
        Multiset.count_erase_of_ne (Ne.symm he),ih,Nat.mul_comm]

lemma neighbor_form (W : Side) (i : ℕ) (v : Vector) :
    mixed W v (coordinate i) 1 1 =
      form v (neighbors W i) + (W.sum.count i : ℚ)*v i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors,form,mixed]
  | cons c W ih =>
    rw [mixed,Multiset.map_cons,Multiset.sum_cons,←mixed,ih,pow_one,pow_one,
      form_coordinate,neighbors_cons,Multiset.sum_cons,Multiset.count_add,Nat.cast_add]
    have add : form v (c.count i • c.erase i+neighbors W i) =
        (c.count i : ℚ)*form v (c.erase i)+form v (neighbors W i) := by
      simp [form,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul]
    rw [add]
    by_cases hi : i∈c
    · have he : form v c=v i+form v (c.erase i) := by
        calc
          _ = form v (i ::ₘ c.erase i) := by rw [Multiset.cons_erase hi]
          _ = _ := by simp [form]
      rw [he]; ring
    · rw [Multiset.count_eq_zero.mpr hi,Nat.cast_zero]; ring

variable {W U : Side} {i j : ℕ}

lemma rowsOf.tail {p : ℕ} {c : Row} (h : rowsOf p (c ::ₘ W)) : rowsOf p W :=
  fun d hd => h d (Multiset.mem_cons.mpr (Or.inr hd))

lemma edge_volume (sw : rowsOf 2 W) : W.sum.card=2*W.card := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons c W ih =>
    rw [Multiset.sum_cons,Multiset.card_add,sw c (by simp),ih sw.tail,Multiset.card_cons]
    omega

lemma neighbor_degree (sw : rowsOf 2 W) (i : ℕ) :
    (neighbors W i).card=W.sum.count i := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors]
  | cons c W ih =>
    rw [neighbors_cons,Multiset.card_add,Multiset.card_nsmul,ih sw.tail,
      Multiset.sum_cons,Multiset.count_add]
    by_cases hi : i∈c
    · rw [Multiset.card_erase_of_mem hi,sw c (by simp)]; simp
    · rw [Multiset.count_eq_zero.mpr hi,zero_mul]

lemma neighbor_edge (sw : rowsOf 2 W) (hm : j∈neighbors W i) : ({i,j}:Row)∈W := by
  induction W using Multiset.induction_on with
  | empty => simp [neighbors] at hm
  | cons c W ih =>
    rw [neighbors_cons,Multiset.mem_add,Multiset.mem_nsmul] at hm
    apply Multiset.mem_cons.mpr
    rcases hm with ⟨hi,hj⟩|h
    · have he := Multiset.count_ne_zero.mp hi
      have hc := Multiset.card_erase_add_one he
      rw [sw c (by simp)] at hc
      obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp (show (c.erase i).card=1 by omega)
      rw [hx,Multiset.mem_singleton] at hj
      have eq := Multiset.cons_erase he
      rw [hx,←hj] at eq
      exact Or.inl eq
    · exact Or.inr (ih sw.tail h)

lemma neighbor_label (sw : rowsOf 2 W) (hm : j∈neighbors W i) : j∈W.sum := by
  have he := neighbor_edge sw hm
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [Multiset.sum_cons,Multiset.mem_add]
  exact Or.inl (by simp)

lemma reciprocal_injective : Function.Injective reciprocal := inv_injective.comp Nat.cast_injective

structure EdgeResidual (W U : Side) : Prop where
  sw : rowsOf 2 W
  su : rowsOf 2 U
  nonempty : W≠0
  cap : W.card≤3
  agg : W.sum=U.sum
  disjoint : ∀ c∈W, c∉U
  same : ∀ i, form reciprocal (neighbors W i)=form reciprocal (neighbors U i)

lemma EdgeResidual.separate (e : EdgeResidual W U) (hi : j∈neighbors W i) :
    j∉neighbors U i :=
  fun h => e.disjoint _ (neighbor_edge e.sw hi) (neighbor_edge e.su h)

lemma EdgeResidual.degrees (e : EdgeResidual W U) (i : ℕ) :
    (neighbors W i).card=(neighbors U i).card := by
  rw [neighbor_degree e.sw,neighbor_degree e.su,e.agg]

lemma EdgeResidual.at_least_two (e : EdgeResidual W U) (hi : i∈W.sum) :
    2≤W.sum.count i := by
  by_contra! h
  have pos := Multiset.count_pos.mpr hi
  have hc : (neighbors W i).card=1 := by rw [neighbor_degree e.sw]; omega
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp hc
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp ((e.degrees i).symm.trans hc)
  have he := e.same i
  rw [ha,hb] at he
  have eq : a=b := reciprocal_injective (by simpa [form] using he)
  exact e.separate (i:=i) (j:=a) (by rw [ha]; simp) (by rw [hb,eq]; simp)

end D7.RowRec
