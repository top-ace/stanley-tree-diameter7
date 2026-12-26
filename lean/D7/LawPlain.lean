import D7.LawUnits

/-! # Passing from a common initial term to the two Laurent tests -/
noncomputable section
open Filter OrderDual
namespace D7.Arc
open Pole SeriesOps Initial Trunk Deck

lemma lift_test {s : Finset ℕ} {f : ℕ → MP} {u : ℕ → Laurent} {v : ℕ → PS}
    (q : ∀ i ∈ s, ∀ᶠ N in atTop, evaluate N (u i)=v i)
    (h : ∑ d ∈ s, evalAt (f d) ratio*v d≠0) :
    ∑ d ∈ s, atZ (f d)*u d≠0 := by
  intro e
  obtain ⟨N,w⟩ := ((eventually_all_finset s
    (p:=fun d N => evaluate N (atZ (f d))=evalAt (f d) ratio ∧ evaluate N (u d)=v d)).mpr
    (fun i hi => (eval_poly (f i)).and (q i hi))).exists
  apply h
  rw [←map_zero (evaluate N),←e,map_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [map_mul,(w d hd).1,(w d hd).2]

theorem plain : RowRec.PlainLaw := by
  intro s hs hp f r hd hf
  have v := combine (R:=Y) (t:=0) zero_ne_one (fun d _ => start_inv d) hs hp f r hd hf
  simp only [bracket,map_zero,zero_mul,sub_zero] at v
  exact lift_test (u:=Pole.y) (fun i _ => by
    filter_upwards [eventually_ge_atTop i] with N h
    exact eval_y h) v

def coherent (w : ℕ → Laurent) :=
  ∃ U : ℕ → PS, (∀ d, 0<d → ∀ᶠ N in atTop, evaluate N (w d)=U d) ∧
    ∃ m c, ∀ d, 0<d → InitialTerm (U d) m c

lemma eval_bracket (w : ℕ → Laurent) (t : ℚ) (U : ℕ → PS)
    (vu : ∀ d, 0<d → ∀ᶠ N in atTop, evaluate N (w d)=U d) {d : ℕ} (hd : 0<d) :
    ∀ᶠ N in atTop, evaluate N (w d-t • (Pole.y d*b 1*w 1))=bracket U t d := by
  filter_upwards [vu d hd,vu 1 (by decide),eventually_ge_atTop d] with N g k m
  rw [map_sub,map_rat_smul,map_mul,map_mul,eval_y m,eval_b (by omega),g,k,
    Algebra.smul_def,MvPowerSeries.algebraMap_apply,bracket,mul_assoc (MvPowerSeries.C t)]
  rfl

theorem law_of (h : ∀ {j : ℕ} {A B : Bag}, Layer j A → Layer j B → A≠B →
    coherent (Seat.responseAt A B)) : RowRec.CommonLaw := by
  intro j A B a b k t ne s hs hp f r hd hf
  obtain ⟨U,q,m,c,e⟩ := h a b k
  have nz := combine ne e hs hp f r hd hf
  exact lift_test (u:=fun d => Seat.responseAt A B d-t •
    (Pole.y d*Pole.b 1*Seat.responseAt A B 1))
    (fun i hi => eval_bracket _ _ _ q (hp i hi)) nz

end D7.Arc
