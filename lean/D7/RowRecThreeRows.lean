import D7.RowRecCutPower

/-!
# Detection of a nonzero three-row change

If the quadratic form vanishes even on the p-th reciprocal direction
and its predecessors, it is first detected by polarization at p/2.
The hypotheses here concern only actual rows and their aggregate and
monic records.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def detectedAt (W U : Side) (d : ℕ) : Prop :=
  (∀ i, i<d → ∀ v, bilinearChange W U (reciprocalPower i) v=0) ∧
    ∃ v, bilinearChange W U (reciprocalPower d) v≠0

def halfDetected (W U : Side) (p : ℕ) : Prop :=
  ∃ d, 0<d ∧ 2*d=p ∧ detectedAt W U d

variable {p : ℕ} {a b c x y z : Row}

lemma ThreeData.bilinear (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p)
    (w : Vector) :
    bilinearChange (three a b c) (three x y z) v w =
      (form v a-form v c)*(form w a-form w x)+(form v b-form v c)*(form w b-form w y) := by
  obtain ⟨ha,hb,hc⟩ := e.matches hv
  have h := congrArg (form w) e.agg
  rw [row_sum,row_sum] at h
  rw [bilinearChange,mixed_three,mixed_three,←ha,←hb,←hc]
  linear_combination form v c*h

lemma ThreeData.detect (e : ThreeData p a b c x y z) {v : Vector} (hv : v∈tests p)
    (diff : form v a≠form v c) :
    ∃ w, bilinearChange (three a b c) (three x y z) v w≠0 := by
  by_contra! bad
  have ha := e.rw a (by simp [three])
  have hb := e.rw b (by simp [three])
  have hy := e.ru y (by simp [three])
  have hn {r t : Row} (hr : r∈three a b c) (ht : t∈three x y z) (h : N r=N t) :
      ∀ i∈r, i∉t :=
    fun i hi hj => e.sep r hr ((shared_root h hi hj).symm ▸ ht)
  have ne : N a≠N b := by
    apply distinct_record e.pos ha hb (e.ru z (by simp [three])) e.agg e.ax e.by'
    intro i hi j hj h
    simp at hi hj
    exact e.sep i (by simp [three]; tauto) (by rw [h]; simp [three]; tauto)
  have h (i : ℕ) := bad (coordinate i)
  simp only [e.bilinear hv,col_form] at h
  have he := proportional_rows ha hb hy (sub_ne_zero.mpr diff)
    (hn (by simp [three]) (by simp [three]) e.ax)
    (hn (by simp [three]) (by simp [three]) e.by') h
  rcases he with he|he
  · exact ne (congrArg N he)
  · exact e.sep a (by simp [three]) (by rw [he]; simp [three])

theorem ThreeData.half (e : ThreeData p a b c x y z)
    (vanish : restrictedZero (three a b c) (three x y z) p) :
    halfDetected (three a b c) (three x y z) p := by
  have t := e.pencil vanish
  let d := (monicRow x-monicRow c).natDegree
  have eq : 2*d=p := t.half.trans ((monicRow_degree c).trans (e.rw _ (by simp [three])))
  have pos : 0<d := t.rpos
  have second : (monicRow y-monicRow c).natDegree=d := t.equal_degree.symm
  have hx := e.ru x (by simp [three])
  have hy := e.ru y (by simp [three])
  have hc := e.rw c (by simp [three])
  have left : (monicRow x-monicRow c).natDegree+d=p := by change d+d=p; omega
  refine ⟨d,pos,eq,?_,?_⟩
  · intro i hi v
    have hz : reciprocalPower i∈tests p := test_power (by omega)
    obtain ⟨h₁,h₂,_⟩ := e.matches hz
    rw [e.bilinear hz,h₁,h₂,reciprocal_before hx hc left.le i hi,
      reciprocal_before hy hc (d:=d) (by omega) i hi,sub_self,zero_mul,zero_mul,zero_add]
  · have hz : reciprocalPower d∈tests p := test_power (by omega)
    apply e.detect hz
    rw [(e.matches hz).1]
    exact reciprocal_first hx hc left (sub_ne_zero.mp t.r_ne)

variable {W U : Side}

lemma match_three (same : (three a b c).map N=U.map N) :
    ∃ x y z, U=three x y z ∧ N a=N x ∧ N b=N y ∧ N c=N z := by
  obtain ⟨x,P,rfl,ax,hP⟩ := extract_record same
  obtain ⟨y,Q,rfl,by',hQ⟩ := extract_record hP
  obtain ⟨z,R,rfl,cz,hR⟩ := extract_record hQ
  have h := map_card hR
  rw [Multiset.card_zero] at h
  rw [Multiset.card_eq_zero.mp h.symm]
  exact ⟨x,y,z,rfl,ax,by',cz⟩

lemma first_aggregate (same : W.sum=U.sum) : Below W U 2 := by
  intro z j hj lt
  rw [show j=1 by omega,rowMoment,rowMoment,←form_sum,←form_sum,same]

lemma three_separate (hp : 0<p) (sw : rowsOf p W) (same : W.map N=U.map N)
    (card : W.card=3) (agg : W.sum=U.sum) (ne : W≠U) :
    ∀ r∈W, r∉U := by
  intro r hr hu
  obtain ⟨P,rfl⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hu
  rw [Multiset.map_cons,Multiset.map_cons,Multiset.cons_inj_right] at same
  rw [Multiset.sum_cons,Multiset.sum_cons,add_left_cancel_iff] at agg
  rw [Multiset.card_cons] at card
  have he := few_rows (by decide : 2≤2) hp
    (fun c hc => sw c (Multiset.mem_cons.mpr (Or.inr hc)))
    same (first_aggregate agg) (Or.inl (by omega))
  exact ne (by rw [he])

theorem three_rows (hp : 0<p) (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) (card : W.card=3) (agg : W.sum=U.sum)
    (ne : W≠U) (vanish : restrictedZero W U p) : halfDetected W U p := by
  have sep := three_separate hp sw same card agg ne
  obtain ⟨a,b,c,h⟩ := Multiset.card_eq_three.mp card
  change W=three a b c at h
  subst W
  obtain ⟨x,y,z,rfl,ax,by',cz⟩ := match_three same
  apply ThreeData.half _ vanish
  exact ⟨hp,sw,su,ax,by',cz,by simpa [three,add_assoc] using agg,sep⟩

end D7.RowRec
