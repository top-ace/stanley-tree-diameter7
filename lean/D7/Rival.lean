import D7.LastRow

/-!
# Simultaneous comparison of the rows of the two largest sizes
-/

noncomputable section
open Polynomial Filter
open scoped Classical Topology
namespace D7.Ratio
open Pole Low

def ratio (p q : Row) (s : ℚ) : ℚ :=
  if p.card=q.card then large (poly p) (poly q) s else short (poly p) (poly q) s

def Tall (p q : Row) := p.card+1=q.card ∨ p.card=q.card

lemma limit {p q : Row} (hne : p≠q) (h : Tall p q) (hd : 0<q.card) :
    ∃ c : ℚ, 1≤c ∧ Tendsto (fun t => t*ratio p q (-t)) atTop (𝓝 c) := by
  rcases h with e | e
  · have ne : p.card ≠ q.card := by omega
    simp only [ratio,ite_eq_right ne]
    exact ⟨1,le_rfl,short_limit (monic p).ne_zero (monic q).ne_zero (by rwa [degree,degree])⟩
  · simp only [ratio,ite_eq_left e]
    exact large_limit (monic p) (monic q) (distinct.ne hne) (by rwa [degree,degree])
      (by rwa [degree])

theorem ratio_positive {p q : Row} (hne : p≠q) (h : Tall p q) (hd : 0<q.card) :
    ∀ᶠ t : ℚ in atTop, 0<ratio p q (-t) := by
  obtain ⟨c,hc,hlim⟩ := limit hne h hd
  filter_upwards [eventually_gt_atTop (0:ℚ),
    hlim.eventually_const_lt (by linarith : 0<c)] with t ht he
  exact pos_of_mul_pos_right he ht.le

variable {I : Type} (S : Finset I) (p : I → Row) (q : Row)

theorem avoid (l : ℕ) (hp : ∀ i ∈ S, positive (p i)) (hq : positive q)
    (hd : 0<q.card) (hne : ∀ i ∈ S, p i ≠ q) (hh : ∀ i ∈ S, Tall (p i) q)
    {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    ∃ᶠ t : ℚ in atTop, 1-t^n+t^m*((l:ℚ)+t)*∑ i ∈ S, ratio (p i) q (-t) ≠ 0 := by
  apply not_eventually.mp
  intro h
  have single := only_one S (fun i t => ratio (p i) q (-t)) l hm hn
    (fun i hi => limit (hne i hi) (hh i hi) hd) h
  obtain ⟨rfl,i,rfl⟩ := single
  have hi := Finset.mem_singleton_self i
  by_cases e : (p i).card=q.card
  · apply no_large (hp i hi) hq e (hne i hi) l hn
    simpa only [badRow,Finset.sum_singleton,ratio,ite_eq_left e] using h
  · apply no_short (hp i hi) hq l hn
    simpa only [badRow,Finset.sum_singleton,ratio,ite_eq_right e] using h

lemma short_value (P Q : Poly) (s : ℚ) :
    L P s + (-L Q s) = short P Q s := by rw [short,sub_eq_add_neg]

lemma distinct_lower {P Q : Poly} {s : ℚ}
    (hp : eval s P ≠ 0) (hq : eval s Q ≠ 0) (hw : eval s (W P Q) ≠ 0) :
    L P s - L Q s ≠ 0 := by
  intro he
  have e := (div_eq_div_iff hp hq).mp (sub_eq_zero.mp he)
  rw [W,eval_sub,eval_mul,eval_mul,e,mul_comm _ (eval s P),sub_self] at hw
  exact hw rfl

def second (Q : Poly) (s : ℚ) : ℚ := L Q s ^ 2 - half Q s

lemma first_positive {Q : Poly} (hq : Q≠0) (hd : 0<Q.natDegree) :
    ∀ᶠ t : ℚ in atTop, 0 < -L Q (-t) := by
  have hg : (0:ℚ) < Q.natDegree := Nat.cast_pos.mpr hd
  have he := (at_minus hq).neg.eventually_const_lt (by linarith : 0 < -(-(Q.natDegree:ℚ)))
  filter_upwards [eventually_gt_atTop (0:ℚ),he] with t ht h
  apply pos_of_mul_pos_right (a:=t) _ ht.le
  simpa only [mul_neg] using h

lemma second_positive {Q : Poly} (hq : Q≠0) (hd : 0<Q.natDegree) :
    ∀ᶠ t : ℚ in atTop, 0 < second Q (-t) := by
  have nd := derivative_ne_zero.mpr hd.ne'
  have h := at_minus hq
  have h' := at_minus nd
  have e : ((derivative Q).natDegree:ℚ) = (Q.natDegree:ℚ)-1 := by
    rw [natDegree_derivative,Nat.cast_sub hd,Nat.cast_one]
  rw [e] at h'
  have g := (h.pow 2).sub ((h'.mul h).div_const 2)
  have hg : (0:ℚ) < Q.natDegree := Nat.cast_pos.mpr hd
  have lim := g.eventually_const_lt
    (show 0 < (-(Q.natDegree:ℚ))^2 - (-((Q.natDegree:ℚ)-1) * (-(Q.natDegree:ℚ)))/2
     by nlinarith)
  filter_upwards [eventually_gt_atTop (0:ℚ),lim,regular nd,regular hq] with t ht a b c
  have idn : t^2*second Q (-t) =
      (t*L Q (-t))^2 - (t*L (derivative Q) (-t))*(t*L Q (-t))/2 := by
    unfold second L half
    field_simp
  exact pos_of_mul_pos_right (idn.symm ▸ a : 0 < t^2*second Q (-t)) (sq_nonneg t)

end D7.Ratio
