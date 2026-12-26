import D7.ZeroFreeRows

/-!
# Consequences of the independent-moment specialization

For every double star the positive rows of size at least two have
known sizes and label products, with multiplicity. If both centres
carry direct terminals the correction terms vanish identically; all
these rows are then determined, without knowledge of root labels.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def positiveRows (a b : Trunk.Side) :=
  (brightRows a + brightRows b).filter fun c => 2 ≤ c.card

def labelProduct (c : Row) := (c.card,c.prod)

lemma bright_positive {s : Trunk.Side} {c : Row} (h : c ∈ brightRows s) : Positive c := by
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  exact row_pos b

lemma zero_offset (s t : Trunk.Side) :
    ∀ c ∈ brightRows s + brightRows t, ∀ i ∈ c, (0:ℚ)-(i:ℚ) ≠ 0 := by
  intro c hc i hi
  have h : Positive c := (Multiset.mem_add.mp hc).elim bright_positive bright_positive
  simpa using (Nat.cast_ne_zero.mpr (h i hi).ne' : (i:ℚ) ≠ 0)

lemma top_at_zero (c : Row) :
    topLabels (0:ℚ) c = (-1:ℚ)^c.card * c.prod := by
  induction c using Multiset.induction_on with
  | empty => simp [topLabels]
  | cons i c ih =>
    rw [topLabels,Multiset.map_cons,Multiset.prod_cons,←topLabels,ih,
      Multiset.card_cons,Multiset.prod_cons,pow_succ,Nat.cast_mul]
    ring

def signedProduct (v : ℕ × ℕ) := (v.1,(-1:ℚ)^v.1 * v.2)

lemma signed_injective : Function.Injective signedProduct := by
  rintro ⟨m,p⟩ ⟨n,q⟩ h
  simp [signedProduct] at h
  obtain ⟨rfl,k⟩ := h
  simp_all

lemma top_as_signed (c : Row) : topDatum (0:ℚ) c = signedProduct (labelProduct c) := by
  rw [topDatum,top_at_zero]
  rfl

variable {a b c d : Trunk.Side}

theorem label_products (m : Trunk.Match a b c d) (e : Aligned a b c d) (n : nu a b = 2) :
    (positiveRows a b).map labelProduct = (positiveRows c d).map labelProduct := by
  apply Multiset.map_injective signed_injective
  rw [Multiset.map_map,Multiset.map_map,← show topDatum (0:ℚ) = signedProduct ∘ labelProduct
    from funext top_as_signed]
  exact upper_data 0 (zero_offset a b) (zero_offset c d) (upper_rows m e n)

lemma no_collision (i : ℕ) : (X:R)-(i:R) ≠ 0 := by
  rw [←map_natCast (C : ℚ →+* R)]
  exact (monic_X_sub_C _).ne_zero

lemma difference_product : Function.Injective (topLabels (X:R)) := by
  let negLabel := fun i : ℕ => -(i:ℚ)
  have k (c : Row) : topLabels (X:R) c = RowRec.product (c.map negLabel) := by
    simp [topLabels,RowRec.product,negLabel,sub_eq_add_neg]
  intro m n h
  rw [k,k] at h
  exact Multiset.map_injective (show Function.Injective negLabel from
    neg_injective.comp Nat.cast_injective) (RowRec.product_injective h)

lemma rows_from_free
    (h : (brightRows a + brightRows b).map (upperRow (X:R)) =
       (brightRows c + brightRows d).map (upperRow (X:R))) : positiveRows a b = positiveRows c d := by
  have hi : Function.Injective (topDatum (X:R)) := by
    intro u v e
    have r := congrArg Prod.snd e
    exact difference_product r
  apply Multiset.map_injective hi
  exact upper_data X (fun _ _ i _ => no_collision i) (fun _ _ i _ => no_collision i) h

theorem terminal_case (m : Trunk.Match a b c d) (e : Aligned a b c d) (n : nu a b = 2)
    (ha : direct a ≠ 0) (hb : direct b ≠ 0) (hc : direct c ≠ 0) (hd : direct d ≠ 0) :
    positiveRows a b = positiveRows c d := by
  have pos := Multiset.card_pos.mpr (nu_two a b |>.mp n).2.2.1
  have hx : embedTwo R X ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr X_ne_zero)
  have k := free_invariant (embedTwo R X) (scan R) hx (scan_unit _) m e (by omega)
  rw [both_terminals (scan_unit _) _ ha hb,both_terminals (scan_unit _) _ hc hd] at k
  exact rows_from_free (mean_from_equal X e k)

theorem visible_terminals (m : Trunk.Match a b c d) (e : Aligned a b c d) (n : nu a b = 2)
    (ha : direct a ≠ 0) (hb : direct b ≠ 0)
    (ka : 2 ≤ (children a).card) (kb : 2 ≤ (children b).card) :
    positiveRows a b = positiveRows c d := by
  rcases State.branching_centres m with ⟨l,r⟩|⟨l,r⟩
  · exact terminal_case m e n ha hb (by rwa [← l.2 ka]) (by rwa [← r.2 kb])
  exact terminal_case m e n ha hb (by rwa [← r.2 kb]) (by rwa [← l.2 ka])

end D7.Zero
