import D7.StateTraceTree

/-!
# Extracting the inverse-parameter coefficient

We use negative rational samples a = −(n+1). The share variation at
a row has first coefficient equal to its cardinality. This procedure
also removes the constant contribution from the internal edges.
-/

noncomputable section
namespace D7.State
open D7.Trunk Filter Topology

def sampleAt (n : ℕ) : ℚ := -(n+1:ℚ)
def FirstAt (f : ℚ → ℚ) (v : ℚ) :=
  Tendsto (fun n => sampleAt n*f (sampleAt n)) atTop (𝓝 v)

lemma sampleAt_neg (n : ℕ) : sampleAt n < 0 := by unfold sampleAt; exact neg_neg_of_pos (by positivity)

lemma sampleAt_inv : Tendsto (fun n => (sampleAt n)⁻¹) atTop (𝓝 0) := by
  simpa only [sampleAt,one_div,inv_neg,neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℚ)).neg

variable {f g : ℚ → ℚ} {u v : ℚ}

lemma FirstAt.zero (h : FirstAt f u) : Tendsto (fun n => f (sampleAt n)) atTop (𝓝 0) := by
  have e := sampleAt_inv.mul (show Tendsto _ _ _ from h)
  rw [zero_mul] at e
  apply e.congr'
  exact Eventually.of_forall fun i => inv_mul_cancel_left₀ (sampleAt_neg i).ne _

lemma FirstAt.add (h : FirstAt f u) (k : FirstAt g v) : FirstAt (fun a => f a + g a) (u+v) := by
  unfold FirstAt at *
  simpa only [mul_add] using h.add k

lemma FirstAt.sub (h : FirstAt f u) (k : FirstAt g v) : FirstAt (fun a => f a - g a) (u-v) := by
  unfold FirstAt at *
  simpa only [mul_sub] using h.sub k

lemma FirstAt.const_mul (h : FirstAt f u) (k : ℚ) : FirstAt (fun a => k*f a) (k*u) := by
  unfold FirstAt at *
  simpa only [mul_left_comm k] using h.const_mul k

lemma FirstAt.mul_const (h : FirstAt f u) (k : ℚ) : FirstAt (fun a => f a*k) (u*k) := by
  unfold FirstAt at *
  simpa only [mul_assoc] using h.mul_const k

lemma FirstAt.bounded (h : FirstAt f 0) (k : Tendsto (fun n => g (sampleAt n)) atTop (𝓝 v)) :
    FirstAt (fun a => f a*g a) 0 := by
  unfold FirstAt at *
  simpa only [mul_assoc,zero_mul] using h.mul k

lemma FirstAt.congr (h : FirstAt f u) (k : ∀ a : ℚ, a < 0 → f a = g a) : FirstAt g u :=
  Tendsto.congr' (Eventually.of_forall fun n => congrArg (sampleAt n * ·)
    (k _ (sampleAt_neg n))) h

lemma FirstAt.constant (h : FirstAt f u) {k : ℚ} (e : ∀ a : ℚ, a < 0 → f a = k) : u = 0 := by
  have t : Tendsto (fun _ : ℕ => k) atTop (𝓝 0) :=
    h.zero.congr' (Eventually.of_forall fun n => e _ (sampleAt_neg n))
  have hk := tendsto_const_nhds_iff.mp t
  have g : FirstAt (fun _ => 0) u := h.congr (fun a ha => (e a ha).trans hk)
  symm
  simpa [FirstAt] using g

lemma first_at_sum {ι : Type} (s : Multiset ι) (f : ι → ℚ → ℚ) (u : ι → ℚ)
    (h : ∀ i ∈ s, FirstAt (f i) (u i)) :
    FirstAt (fun a => (s.map (fun i => f i a)).sum) (s.map u).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [FirstAt]
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).add
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma first_reciprocal (i : ℕ) : FirstAt (fun a : ℚ => (a-i)⁻¹) 1 := by
  have l := (sampleAt_inv.const_mul (i:ℚ)).const_sub 1
  rw [mul_zero,sub_zero] at l
  have h := l.inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have hn := (sampleAt_neg n).ne
  have hi := pole_avoid (sampleAt_neg n) i
  field_simp

lemma first_sigma (c : Row) : FirstAt (fun a => sigmaRow a c) c.card := by
  have h := first_at_sum c (fun i a => (a-i)⁻¹) (fun _ => 1)
    (fun i _ => first_reciprocal i)
  simpa [Multiset.map_const',sigmaRow] using h

lemma shade_limit {c : Row} (h : 0 < c.card) :
    Tendsto (fun n => (shadeDiff (sampleAt n) c).fst) atTop (𝓝 (if c.card=1 then -1 else 0)) := by
  by_cases hc : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
    rw [ite_eq_left hc]
    have e := (sampleAt_inv.const_mul (i:ℚ)).const_sub 1
    rw [mul_zero,sub_zero] at e
    apply e.neg.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [shade_difference (sampleAt_neg _) h,ite_eq_left hc]
    simp only [residue,Multiset.map_singleton,Multiset.prod_singleton]
    have hn := (sampleAt_neg n).ne
    field_simp
  rw [ite_eq_right hc]
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [shade_difference (sampleAt_neg _) h,ite_eq_right hc]

end D7.State
