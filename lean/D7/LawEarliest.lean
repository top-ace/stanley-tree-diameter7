import D7.LawInitial

/-! # No increment modifies a monomial below all the barriers -/
noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.Arc
open SeriesOps Initial Cutoff

variable {j : ℕ}

lemma earliest (a : Input j) :
    ∃ m c, InitialTerm (principal a) m c ∧ ∀ p ∈ a.terms, toLex m < toLex (barrier j p) := by
  obtain ⟨p,hp⟩ := choose_term a
  have hw := main_witness a hp
  let S := (candidates a).filter (fun u => MvPowerSeries.coeff u (principal a)≠0)
  have mem : bump p (j+1) ∈ S := Finset.mem_filter.mpr ⟨main_support a hw,hw⟩
  obtain ⟨m,hm,best⟩ := S.exists_min_image toLex ⟨_,mem⟩
  refine ⟨m,MvPowerSeries.coeff m (principal a),⟨rfl,(Finset.mem_filter.mp hm).2,?_⟩,?_⟩
  · intro u hu
    by_contra ne
    exact hu.not_ge (best u (Finset.mem_filter.mpr ⟨main_support a ne,ne⟩))
  intro v hv
  exact lt_of_le_of_lt (best _ mem) ((before_barrier a hp.1).trans_le (hp.2.1 v hv))

variable (T : Table j)

def totalLevel (d N : ℕ) := ∑ h ∈ T.roots, op (readLevel j h d N) (T.poly h)

lemma total_zero {d : ℕ} (hd : 0<d) : totalLevel T d 0=principal (collect T) := by
  rw [totalLevel,principal,collect_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [apply_op]
  simp only [read_base j hd (Nat.zero_le h),←Finset.sum_mul,shifted_sum]
  rfl

lemma total_rise (d N : ℕ) :
    totalLevel T d (N+1)-totalLevel T d N=∑ h ∈ T.roots, op (rise j h d N) (T.poly h) := by
  rw [totalLevel,totalLevel,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  simp only [apply_op,←Finset.sum_sub_distrib,rise,mul_sub]

lemma rise_late {d : ℕ} (hd : 0<d) (N : ℕ) {v : Mon}
    (e : MvPowerSeries.coeff v (totalLevel T d (N+1))≠MvPowerSeries.coeff v (totalLevel T d N)) :
    ∃ p∈(collect T).terms, toLex (barrier j p)<toLex v := by
  have nz := sub_ne_zero.mpr e
  rw [←map_sub,total_rise,map_sum] at nz
  obtain ⟨h,hh,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have lt : h<N+1 := by
    by_contra! g
    have u : op (rise j h d N) (T.poly h)=0 := by
      rw [apply_op]
      exact Finset.sum_eq_zero fun n _ => by
        rw [rise,read_base _ hd g,read_base _ hd (by omega),sub_self,mul_zero]
    rw [u,map_zero] at ne
    exact ne rfl
  obtain ⟨n,hn,q⟩ := changed (j:=j) _ lt (rise_ignore j h d N)
    (rise_dvd (T.pos h hh) j d N) _ ne
  exact ⟨(h,n),Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩,q⟩

end D7.Arc
