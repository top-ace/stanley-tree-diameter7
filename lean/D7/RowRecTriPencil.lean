import D7.RowRecTriData

/-!
# Three rows: the pencil from reciprocal tests

Polarization with y_p gives all weighted lower moments. The product
identity comes from the given aggregate, and each of the three scalar
shifts is nonzero after cancellation.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def quadraticChange (W U : Side) (z : Vector) := rowMoment W z 2-rowMoment U z 2

def bilinearChange (W U : Side) (v z : Vector) := mixed W v z 1 1-mixed U v z 1 1

def restrictedZero (W U : Side) (p : ℕ) : Prop :=
  ∀ v∈tests (p+1), quadraticChange W U v=0

lemma form_add (v z : Vector) (c : Row) : form (v+z) c=form v c+form z c := by
  simp only [form,Pi.add_apply,Multiset.sum_map_add]

lemma polarize (W : Side) (v z : Vector) :
    rowMoment W (v+z) 2 = rowMoment W v 2 + rowMoment W z 2 + 2*mixed W v z 1 1 := by
  induction W using Multiset.induction_on with
  | empty => simp [rowMoment,moment,mixed]
  | cons c W ih =>
    rw [rowMoment_cons,rowMoment_cons,rowMoment_cons,ih,form_add]
    unfold mixed
    rw [Multiset.map_cons,Multiset.sum_cons]
    ring

lemma bilinear_identity (W U : Side) (v z : Vector) :
    2*bilinearChange W U v z =
      quadraticChange W U (v+z)-quadraticChange W U v-quadraticChange W U z := by
  unfold bilinearChange quadraticChange
  rw [polarize,polarize]
  ring

lemma restrictedZero.polar {W U : Side} {p : ℕ} (h : restrictedZero W U p)
    {v z : Vector} (hv : v∈tests (p+1)) (hz : z∈tests (p+1)) :
    bilinearChange W U v z=0 := by
  have e := bilinear_identity W U v z
  rw [h _ (Submodule.add_mem _ hv hz),h _ hv,h _ hz] at e
  linarith

lemma row_sum (z : Vector) (a b c : Row) :
    form z (a+b+c)=form z a+form z b+form z c := by simp [form]

lemma mixed_three (a b c : Row) (v z : Vector) :
    mixed (three a b c) v z 1 1=form v a*form z a+form v b*form z b+form v c*form z c := by
  simp [mixed,three,add_assoc]

variable {p : ℕ} {a b c x y z : Row}

lemma ThreeData.shifts (e : ThreeData p a b c x y z) :
    shift a x≠0 ∧ shift b y≠0 ∧ shift c z≠0 := by
  have sep {r s : Row} (hr : r∈three a b c) (hs : s∈three x y z) : r≠s :=
    fun he => e.sep r hr (he.symm ▸ hs)
  exact ⟨shift_ne e.ax (sep (by simp [three]) (by simp [three])),
    shift_ne e.by' (sep (by simp [three]) (by simp [three])),
    shift_ne e.cz (sep (by simp [three]) (by simp [three]))⟩

lemma ThreeData.last (e : ThreeData p a b c x y z) :
    form (reciprocalPower p) a-form (reciprocalPower p) x= -(p:ℚ)*shift a x ∧
    form (reciprocalPower p) b-form (reciprocalPower p) y= -(p:ℚ)*shift b y ∧
    form (reciprocalPower p) c-form (reciprocalPower p) z= -(p:ℚ)*shift c z := by
  exact ⟨next_power e.pos (e.rw a (by simp [three])) (e.ru x (by simp [three])) e.ax,
    next_power e.pos (e.rw b (by simp [three])) (e.ru y (by simp [three])) e.by',
    next_power e.pos (e.rw c (by simp [three])) (e.ru z (by simp [three])) e.cz⟩

lemma ThreeData.shift_sum (e : ThreeData p a b c x y z) :
    shift a x+shift b y+shift c z=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := e.last
  have h := congrArg (form (reciprocalPower p)) e.agg
  rw [row_sum,row_sum] at h
  apply mul_left_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr e.pos.ne')
  linear_combination h₁+h₂+h₃-h

lemma ThreeData.matches (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p) :
    form v a=form v x ∧ form v b=form v y ∧ form v c=form v z := by
  exact ⟨N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.ax hv,
    N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.by' hv,
    N_test (e.rw _ (by simp [three])) (e.ru _ (by simp [three])) e.cz hv⟩

lemma ThreeData.weighted (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) (v : Vector) (hv : v∈tests p) :
    shift a x*form v a + shift b y*form v b + shift c z*form v c=0 := by
  obtain ⟨h₁,h₂,h₃⟩ := e.last
  obtain ⟨e₁,e₂,e₃⟩ := e.matches hv
  have h := vanish.polar (test_power (Nat.lt_succ_self p)) (tests_mono (Nat.le_succ p) hv)
  rw [bilinearChange,mixed_three,mixed_three,←e₁,←e₂,←e₃] at h
  apply mul_left_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr e.pos.ne')
  linear_combination form v a*h₁+form v b*h₂+form v c*h₃-h

theorem ThreeData.pencil (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) :
    Pencil (monicRow c) (monicRow x-monicRow c) (monicRow y-monicRow c)
      (shift a x) (shift b y) (shift c z) := by
  obtain ⟨ha,hb,hc⟩ := e.shifts
  have dx : N x≠N c := by rw [←e.ax]; exact e.different.1
  have dy : N y≠N c := by rw [←e.by']; exact e.different.2
  have c₀ := e.rw c (by simp [three])
  refine ⟨ha,hb,hc,e.shift_sum,(monicRow_monic c).ne_zero,
    size_positive_diff dx,size_positive_diff dy,?_,?_,?_,?_⟩
  · rw [monicRow_degree,c₀]; exact size_below_diff (e.ru x (by simp [three])) c₀ dx
  · rw [monicRow_degree,c₀]; exact size_below_diff (e.ru y (by simp [three])) c₀ dy
  · have prod := congrArg monicRow e.agg
    simp only [monicRow_add] at prod
    rw [add_sub_cancel,add_sub_cancel,←shift_eq e.ax,←shift_eq e.by',
      show monicRow c-C (shift c z)=monicRow z by linear_combination shift_eq e.cz]
    exact prod
  · rw [add_sub_cancel,add_sub_cancel,←shift_eq e.ax,←shift_eq e.by',monicRow_degree,c₀]
    exact log_bound (e.rw _ (by simp [three])) (e.rw _ (by simp [three])) c₀ _ _ _
      (fun k hk => e.weighted vanish _ (test_power hk))

end D7.RowRec
