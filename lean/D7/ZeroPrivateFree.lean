import D7.ZeroPrivateVariation

/-!
# The case of a unique zero vertex

The incidence weight at the unique zero is nonzero. Its neighbours
include the opposite centre, without distinguishing that centre from
a positive child of the same type. This is precisely the input needed
by the marked-centre reconstruction.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def kindGrid (l : Multiset Kind) : B := (l.map fun k => X^k.1*C ((X:R)^k.2)).sum

lemma grid_sample (l : Multiset Kind) (y z : ℚ) :
    atPair z y (kindGrid l) = typeValue y z l := by
  have h : atPair z y X=y := eval₂_X _ _
  have k (p : R) : atPair z y (C p)=eval z p := eval₂_C _ _
  simp [kindGrid,typeValue,map_multiset_sum,Multiset.map_map,h,k]

lemma grid_map (l : Multiset Kind) : (kindGrid l).map (embedY ℚ) = neighbourPoly l := by
  change (mapRingHom (embedY ℚ)) (kindGrid l) = _
  simp [kindGrid,neighbourPoly,map_multiset_sum,Multiset.map_map,formalZ,varY]

lemma kind_grid_inj {l k : Multiset Kind}
    (h : ∀ y z : ℚ, 1<z → z<y → typeValue y z l=typeValue y z k) : l=k := by
  have eq : kindGrid l=kindGrid k := by
    ext i : 2
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (1:ℚ)).mono
    intro z hz
    have he : (kindGrid l).map (evalRingHom z)=(kindGrid k).map (evalRingHom z) := by
      apply eq_of_infinite_eval_eq
      apply (Set.Ioi_infinite z).mono
      intro y hy
      change eval y _=eval y _
      rw [eval_map,eval_map]
      exact (grid_sample l y z).trans ((h y z hz hy).trans (grid_sample k y z).symm)
    change evalRingHom z _ = evalRingHom z _
    rw [←coeff_map,←coeff_map,he]
  exact neighbour_injective (by rw [←grid_map,←grid_map,eq])

lemma rate_ne_one {y g : ℚ} (hy : 1<y) (hg : 0<g) (p : ℕ) : rateRatio y g p≠1 := by
  have hp := zero_lt_one.trans hy
  have hn := (normal_pos hp hg p).ne'
  intro h
  rw [rateRatio,ratio,div_eq_one_iff_eq hp.ne',div_eq_iff hn,normal] at h
  have e : g*y^p*(y-1)=0 := by linear_combination -h
  exact (mul_pos (mul_pos hg (pow_pos hp p)) (sub_pos.mpr hy)).ne' e

lemma incidence_parameter {y z : ℚ} (hz : 1<z) (hy : z<y) :
    ∃ g : ℚ, 0<g ∧ y+g=z*(1+g) := by
  refine ⟨(y-z)/(z-1),div_pos (sub_pos.mpr hy) (sub_pos.mpr hz),?_⟩
  have h := sub_ne_zero.mpr hz.ne'
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma no_row_score (ht : zeroRows t=0) (y z g : ℚ) (s : Trunk.Side) :
    dataScore y z (rateRatio y g) s t =
      (rateRatio y g (degree s)-1)*typeValue y z (centreType t ::ₘ neighbours s) := by
  simp [dataScore,allZero,widths,ht,jointCorrection,centre_value,typeValue,weightTerm,centreType,
    Trunk.degree]
  ring

lemma near_kinds (h : Seat.Isolated s) (e : Seat.Isolated u) (ht : Alive t) (hv : Alive v)
    (k : centreType t ::ₘ neighbours s = centreType v ::ₘ neighbours u) :
    centreType t ::ₘ childKinds s = centreType v ::ₘ childKinds u ∧ direct s=direct u := by
  have a := congrArg (Multiset.filter fun i : Kind => i.1≠0) k
  rw [Multiset.filter_cons,Multiset.filter_cons,actual_neighbours,actual_neighbours] at a
  have b : centreType t ::ₘ litKinds s = centreType v ::ₘ litKinds u := by
    simpa only [ite_eq_left (centre_positive ht).ne',ite_eq_left (centre_positive hv).ne',
      Multiset.singleton_add,litKinds] using a
  constructor
  · simpa only [child_kinds_split,widths,h.2,e.2,Multiset.map_zero,zero_add,litKinds] using b
  rw [neighbours_parts,neighbours_parts,add_comm,add_comm ((direct u).map tipType),
    ←Multiset.cons_add,←Multiset.cons_add] at k
  change centreType t ::ₘ litKinds s + _ = centreType v ::ₘ litKinds u + _ at k
  rw [b] at k
  exact Multiset.map_injective tipType_inj (add_left_cancel k)

theorem Quiet.unique_zero (m : Quiet s t u v) (ht : zeroRows t=0) : Single.Prepared s t u v := by
  have hv : zeroRows v=0 := Multiset.card_eq_zero.mp (m.counts.symm.trans (by rw [ht];rfl))
  have d := m.widths
  simp only [Trunk.widths,ht,hv,Multiset.map_zero,Multiset.cons_zero,Multiset.singleton_inj] at d
  have k : centreType t ::ₘ neighbours s=centreType v ::ₘ neighbours u := by
    apply kind_grid_inj
    intro y z hz hy
    obtain ⟨g,hg,he⟩ := incidence_parameter hz hy
    have a := m.data_score y z g (zero_lt_one.trans (hz.trans hy)) hg he
    rw [no_row_score ht,no_row_score hv,←d] at a
    exact mul_left_cancel₀ (sub_ne_zero.mpr (rate_ne_one (hz.trans hy) hg _)) a
  obtain ⟨near,tips⟩ := near_kinds m.left m.symm.left m.trees.right m.trees.right' k
  have c : centreType s=centreType u := Prod.ext d (m.bare.trans m.bare'.symm)
  have e := m.trees.interior
  rw [inner,inner,centres,centres,c,allChildren,allChildren,Multiset.map_add,
    Multiset.map_add] at e
  have q : childKinds t=childKinds v := by
    have he := add_left_cancel (a:={centreType u}) (by
      rw [←add_assoc,←add_assoc (b:=({centreType v}:Multiset Kind))]
      exact e : ({centreType u}:Multiset Kind) + ({centreType t}+(childKinds s+childKinds t)) =
        {centreType u}+({centreType v}+(childKinds u+childKinds v)))
    rw [←add_assoc,←add_assoc,Multiset.singleton_add,Multiset.singleton_add,near] at he
    exact add_left_cancel he
  exact ⟨m.empty.trans m.empty'.symm,ht.trans hv.symm,tips,near,q,fun h => (h ht).elim⟩

end D7.Zero
