import D7.QuietRecords

/-! # Recovery when at most one width remains -/
noncomputable section
open Polynomial hiding degree
namespace D7.Quiet
open Trunk State
open RowRec (N merge group form curve)

variable {s t u v : Side} {a b p : ℕ} {A B : Rows}

lemma singleton_rows (h : ∀ c∈A, c.card=1) :
    A.sum.map (fun i => ({i}:Row))=A := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons c A ih =>
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (h c (Multiset.mem_cons_self ..))
    rw [Multiset.sum_cons,Multiset.map_add,Multiset.map_singleton,Multiset.singleton_add,
      ih (fun d hd => h d (Multiset.mem_cons_of_mem hd))]

lemma merged_polys (a b : ℕ) (hp : 0<p) (h : ∀ c∈A, c.card=p) :
    (A.map (merge a b)).map (form curve) =
    (A.map (collapsed a b)).map (fun q => C (p:ℚ)*q) := by
  rw [Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro c hc
  simp only [Function.comp_apply,collapsed,proportion,merge,Multiset.card_map,h c hc,
    ←mul_assoc,←map_mul,mul_inv_cancel₀ (show (p:ℚ)≠0 from Nat.cast_ne_zero.mpr hp.ne'),map_one,one_mul]

lemma Records.uniform (e : Records a b A B) (h : ∀ c∈A+B, c.card=p) : A=B := by
  have f (c : Row) (hc : c∈A) := h c (Multiset.mem_add.mpr (.inl hc))
  have g (c : Row) (hc : c∈B) := h c (Multiset.mem_add.mpr (.inr hc))
  by_cases hp : 2≤p
  · apply RowRec.merger e.lo e.lt hp h e.monic
    apply Multiset.map_injective RowRec.curve_injective
    rw [merged_polys a b (by omega : 0<p) f,merged_polys a b (by omega : 0<p) g,e.ratios]
  have z (c : Row) (hc : c∈A+B) : c.card=1 := by
    have := (e.valid c hc).1
    have := h c hc
    omega
  exact (singleton_rows (A:=A) (fun c hc => z c (Multiset.mem_add.mpr (.inl hc)))).symm.trans
    (by rw [e.total];exact singleton_rows (fun c hc => z c (Multiset.mem_add.mpr (.inr hc))))

theorem single (m : Singular s t u v) (d : direct t=direct v) (f : positive t=positive v)
    (p : ℕ) (h : ∀ n : ℕ, 0<n → n≠p →
      group (zeroRows s+zeroRows t) n=group (zeroRows u+zeroRows v) n) :
    allChildren s t=allChildren u v := by
  refine m.finish ?_ f
  by_cases ne : Trunk.leaves s=Trunk.leaves t
  · obtain ⟨a,b⟩ := m.labels_same ne
    exact same_head_dark m.compare m.lit ne a b (m.dark_monic d (by rw [unpadded,unpadded,f]))
  obtain ⟨a,b,e⟩ := records m d f ne
  apply remove_equal
  refine e.reduce.uniform (p:=p) (fun c hc => ?_)
  by_contra bad
  exact remain_size hc (h _ (e.reduce.valid c hc).1 bad)

end D7.Quiet
