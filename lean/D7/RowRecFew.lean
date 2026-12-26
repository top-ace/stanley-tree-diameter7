import D7.RowRecLevels

/-!
# Few rows with common deleted-constant data

Remove common rows. A matched pair cannot use the same label. If the
residual length is at most 2h-3, one side uses any specified label in
at most h-2 rows. Level recovery then forces a common row. The separate
two-row argument also handles h=2.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

lemma hits_cons (c : Row) (W : Side) (a : ℕ) :
    (hits (c ::ₘ W) a).card = (if a∈c then 1 else 0)+(hits W a).card := by
  rw [hits,Multiset.filter_cons,Multiset.card_add]
  split <;> simp [hits]

lemma disjoint_hits {W U : Side} (same : W.map N=U.map N)
    (disjoint : ∀ c ∈ W, c ∉ U) (a : ℕ) :
    (hits W a).card+(hits U a).card ≤ W.card := by
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at same
  induction same with
  | zero => simp [hits]
  | @cons c d W U he _ ih =>
    have lower := ih (fun r hr hr' => disjoint r (Multiset.mem_cons.mpr (Or.inr hr))
      (Multiset.mem_cons.mpr (Or.inr hr')))
    have ne : c≠d := fun eq => disjoint c (Multiset.mem_cons.mpr (Or.inl rfl))
      (Multiset.mem_cons.mpr (Or.inl eq))
    have hn : ¬ (a∈c ∧ a∈d) := fun h => ne (shared_root he h.1 h.2)
    rw [hits_cons,hits_cons,Multiset.card_cons]
    split <;> split <;> simp_all only [not_true_eq_false,not_false_eq_true,and_self] <;> omega

lemma side_residual {W U : Side} (same : W.card=U.card) (ne : W≠U) : W-U≠0 := by
  intro h
  have e := Multiset.sub_add_inter W U
  have g := Multiset.sub_add_inter U W
  rw [h,zero_add] at e
  rw [Multiset.inter_comm,e] at g
  have hg := congrArg Multiset.card g
  rw [Multiset.card_add] at hg
  rw [Multiset.card_eq_zero.mp (by omega : (U-W).card=0),zero_add] at g
  exact ne g

lemma map_card {α : Type*} {f : Row → α} {W U : Side} (h : W.map f=U.map f) :
    W.card=U.card := by simpa using congrArg Multiset.card h

variable {W U : Side} {h p : ℕ}

lemma Below.few_large (low : Below W U h) (size : ∀ c∈W, 0<c.card)
    (same : W.map N=U.map N) (cap : W.card+3 ≤ 2*h) : W=U := by
  by_contra ne
  have hn := side_residual (map_card same) ne
  obtain ⟨c,hc⟩ := Multiset.exists_mem_of_ne_zero hn
  have pos := size c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp pos)
  have cnt := disjoint_hits (cancel_records same) (fun _ hx => no_common hx) a
  have le := Multiset.card_le_card (Multiset.sub_le_self W U)
  have few : (hits (W-U) a).card+1<h := by
    by_contra! bad
    have hl : (hits (U-W) a).card+1<h := by omega
    have eh := congrArg Multiset.card (low.cancel.symm.sparse hl)
    rw [mult_card,mult_card] at eh
    omega
  exact no_common hc (low.cancel.hit_common few hc ha)

lemma Below.two (low : Below W U h) (hh : 2≤h) (hp : 0<p)
    (size : ∀ c∈W, c.card=p) (same : W.map N=U.map N) (card : W.card=2) : W=U := by
  have card' := (map_card same).symm.trans card
  obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp card
  obtain ⟨r,s,rfl⟩ := Multiset.card_eq_two.mp card'
  have hc := size c (by simp)
  have hd := size d (by simp)
  have roots : c+d=r+s := by simpa using low.aggregate hh
  apply two_rows (hc.symm ▸ hp) (hc.trans hd.symm) roots
  simpa using same

theorem few_rows (hh : 2≤h) (hp : 0<p) (size : ∀ c∈W, c.card=p)
    (same : W.map N=U.map N) (low : Below W U h)
    (cap : W.card≤h ∨ W.card+3≤2*h) : W=U := by
  by_cases small : W.card<h
  · exact low.recover (map_card same) small
  by_cases two : h=2
  · exact low.two hh hp size same (by omega)
  apply low.few_large _ same (by omega)
  intro c hc
  rw [size c hc]; exact hp

end D7.RowRec
