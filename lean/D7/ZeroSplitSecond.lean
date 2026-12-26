import D7.ZeroSquareMinor

/-!
# Splitting the equal-profile aggregates up to one simultaneous reversal

The derivative of the minor has known square and known nonzero scale.
The sum of the two residuals was already fixed by the combined data.
Consequently both residuals, and then every size class, are aligned
by a single choice of orientation.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma formalD_sum (rows : Combined s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    formalD s + formalD t = formalD u + formalD v := by
  unfold formalD residualSum
  linear_combination neighbours_total formalY labelZ heads -
    combined_rows labelZ rows (gap formalY formalA)

lemma right_twin (e : Aligned s t u v) (pair : Twin s t) : Twin u v :=
  ⟨e.headA.symm.trans (pair.1.trans e.headB),e.sizesA.symm.trans (pair.2.trans e.sizesB)⟩

lemma formalD_square (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    (formalD t - formalD s)^2 = (formalD v - formalD u)^2 := by
  have reg : AllRegular formalY formalA := full_regular formalZ_ne
  have h := (balanced_from_match m e pair rows sq heads).minor_sq reg.1 reg.2.1 (joined_equal m)
  have l := minor_slope formalY labelZ formalA pair e.left reg.1 reg.2.2.1
  have r := minor_slope formalY labelZ formalA (right_twin e pair) e.right reg.1 reg.2.2.1
  have eq := twin_values formalY formalA (s:=s) (t:=u) ⟨e.headA,e.sizesA⟩
  unfold polynomialSide at h
  rw [l,r,← eq.1,← eq.2] at h
  let scale := delta formalY * (plain formalY formalA s * chosen formalY s)
  change (scale * (formalD t - formalD s))^2 = (scale * (formalD v - formalD u))^2 at h
  rw [mul_pow scale,mul_pow scale] at h
  exact mul_left_cancel₀
    (pow_ne_zero 2 (minor_scale_ne formalY formalA reg.1 (varY_ne_one _) reg.2.2.1 s)) h

lemma equal_square_pair {a b c d : JointField}
    (hs : a+b=c+d) (hd : (b-a)^2 = (d-c)^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hn : (4:JointField) ≠ 0 := by
    let _ := label_char_zero
    have ne : (4 : Polynomial LabelField) ≠ 0 := by norm_num
    simpa only [map_ofNat] using embedY_ne ne
  apply D7.Edges.pair_eq hs
  apply mul_left_cancel₀ hn
  linear_combination (a+b+c+d)*hs - hd

theorem split_symmetric (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (heads : neighbours s + neighbours t = neighbours u + neighbours v) :
    (SideData s u ∧ SideData t v) ∨ (SideData s v ∧ SideData t u) := by
  have k := formalD_square m e pair rows sq heads
  rcases equal_square_pair (formalD_sum rows heads) k with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨side_from_residual e.sizesA l,side_from_residual e.sizesB r⟩
  exact .inr ⟨side_from_residual (pair.2.trans e.sizesB) l,
    side_from_residual (pair.2.symm.trans e.sizesA) r⟩

lemma no_positive_neighbours (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (rows : Combined s t u v) (h : positive s + positive t = 0) :
    neighbours s + neighbours t = neighbours u + neighbours v := by
  have k := no_lit_heads formalY labelZ m e rows h
  rw [neighbour_lift,neighbour_lift,neighbour_lift,neighbour_lift,← map_add,← map_add] at k
  apply neighbour_injective
  simpa only [neighbourPoly,Multiset.map_add,Multiset.sum_add] using embedY_inj _ k

def SideLabels (s u : Trunk.Side) : Prop :=
  direct s = direct u ∧ ∀ p, (RowRec.group (zeroRows s) p).sum = (RowRec.group (zeroRows u) p).sum

lemma labels_of_side (e : SideData s u) (hs : positive s = 0) (hu : positive u = 0) :
    SideLabels s u := ⟨direct_of_data e hs hu,e.2⟩

theorem split_twin_no_positive (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (pair : Twin s t) (rows : Combined s t u v) (sq : CombinedSquares s t u v)
    (h : positive s + positive t = 0) :
    (SideLabels s u ∧ SideLabels t v) ∨ (SideLabels s v ∧ SideLabels t u) := by
  obtain ⟨hs,ht⟩ : positive s = 0 ∧ positive t = 0 := by simpa using h
  obtain ⟨hu,hv⟩ := no_lit_transfer m e h
  rcases split_symmetric m e pair rows sq (no_positive_neighbours m e rows h) with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨labels_of_side l hs hu,labels_of_side r ht hv⟩
  exact .inr ⟨labels_of_side l hs hv,labels_of_side r ht hu⟩

end D7.Zero
