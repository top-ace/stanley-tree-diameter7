import D7.RowRecStarNext

/-!
# Dividing the total between direct labels and spokes
-/

noncomputable section
open Polynomial
namespace D7.RowRec
open Trunk (direct leaves zeroRows)

variable {s t u v : Trunk.Side}

lemma star_F_next (h : ℕ) (W : Side) : (F h curve W).Monic ∧
    (F h curve W).nextCoeff = (rising curve h W.card).nextCoeff + form curve W.sum := by
  have m : (full curve W).Monic := product_monic _
  exact ⟨(star_transform curve h m).1,by rw [F,star_next _ _ m,full_degree,star_full_next]⟩

lemma star_G_next {W : Side} (h : 2≤W.card) : (G curve W).Monic ∧
    (G curve W).nextCoeff = (rising curve 1 (W.card-1)).nextCoeff + form curve W.sum := by
  have m : (full curve W).Monic := product_monic _
  have d : 2≤(full curve W).natDegree := by rw [full_degree];exact h
  obtain ⟨md,deg⟩ := star_division m (by omega)
  exact ⟨(star_transform curve 1 md).1,by
    rw [G,star_next _ _ md,deg,star_div_next m d,full_degree,star_full_next]⟩

lemma StarData.isolate_total (e : StarData s t u v) : (zeroRows t).sum=(zeroRows v).sum := by
  apply D7.Zero.label_injective
  rw [←row_weight_one,←row_weight_one,e.isolate_sum]

lemma StarData.isolate_next (e : StarData s t u v) :
    (F (leaves t) curve (zeroRows t)).nextCoeff=(F (leaves v) curve (zeroRows v)).nextCoeff := by
  rw [(star_F_next _ _).2,(star_F_next _ (zeroRows v)).2,e.isolate_total,e.other_count]
  by_cases ht : zeroRows t=0
  · simp [e.no_other ht,rising]
  rw [show leaves t=leaves v from congrArg Prod.snd (e.mark ht)]

theorem StarData.spoke_total (e : StarData s t u v) (h : 2≤(zeroRows s).card) :
    (zeroRows s).sum=(zeroRows u).sum := by
  have k := congrArg (Polynomial.map (atLabels curve)) (star_factors e.toOne)
  rw [Polynomial.map_mul,Polynomial.map_mul,labels_F,labels_F,labels_G,labels_G] at k
  have l := congrArg nextCoeff k
  obtain ⟨m,q⟩ := star_G_next h
  obtain ⟨n,r⟩ := star_G_next (h.trans_eq e.count)
  rw [Monic.nextCoeff_mul m (star_F_next _ _).1,Monic.nextCoeff_mul n (star_F_next _ _).1,
    e.isolate_next,q,r,e.count] at l
  exact curve_injective (add_left_cancel (add_right_cancel l))

theorem StarData.direct_eq (e : StarData s t u v) (h : 2≤(zeroRows s).card) :
    direct s=direct u := by
  have k := e.bare_labels
  rw [bareLabels,bareLabels,e.spoke_total h] at k
  exact add_right_cancel k

end D7.RowRec
