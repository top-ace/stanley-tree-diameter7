import D7.StateSizeLayer

/-!
# Positive and separating values for the width filter

All sufficiently large rational samples make each row loss positive.
Outside a finite exceptional set the samples also distinguish every
pair of equal-width rows in the two trees.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial Filter

def lossPoly (c : Row) : Uni := X^c.card-terminalPolynomial c
def rich (l : ℚ) (s : Side) :=
  0<l ∧ (Trunk.leaves s:ℚ)<l ∧ (∀ i ∈ direct s, (i:ℚ)<l) ∧
    (∀ c ∈ zeroRows s, 0<cutLoss l c) ∧ (∀ c ∈ unpadded s, 0<cutLoss l c)

variable {l : ℚ} {s t u v : Side} {c d : Row} {A B : Multiset Row}

lemma loss_pos (h : validRow c) (k : ∀ i ∈ c, (i:ℚ)<l) : 0 < cutLoss l c := by
  have e := Multiset.prod_map_lt_prod_map (Multiset.card_pos.mp h.1)
    (fun i : ℕ => l-i) (fun _ => l) (fun i hi => sub_pos.mpr (k i hi))
    (fun i hi => sub_lt_self _ (Nat.cast_pos.mpr (h.2 i hi)))
  rw [Multiset.map_const',Multiset.prod_replicate] at e
  exact sub_pos.mpr e

lemma large_rows (c : Row) : ∀ᶠ l : ℚ in atTop, ∀ i ∈ c, (i:ℚ)<l :=
  (eventually_all_finite c.finite_toSet).mpr (fun i _ => eventually_gt_atTop (i:ℚ))

lemma valid_losses (hv : ∀ c ∈ A, validRow c) :
    ∀ᶠ l : ℚ in atTop, ∀ c ∈ A, 0<cutLoss l c :=
  (eventually_all_finite A.finite_toSet).mpr (fun c hc =>
    (large_rows c).mono (fun _ h => loss_pos (hv c hc) h))

lemma large_rich (s : Side) : ∀ᶠ l : ℚ in atTop, rich l s :=
  (eventually_gt_atTop _).and ((eventually_gt_atTop _).and ((large_rows _).and
    ((valid_losses fun _ hc => valid_zero hc).and (valid_losses (valid_unpadded s)))))

lemma rich.hi (h : rich l s) : (Trunk.leaves s:ℚ)<l := h.2.1
lemma rich.loss (h : rich l s) (e : c ∈ zeroRows s) : 0<cutLoss l c := h.2.2.2.1 _ e

lemma rich.positive (h : rich l s) : 0<brightLoss l s :=
  mul_pos (rational_prod_pos _ _ (fun i hi => sub_pos.mpr (h.2.2.1 i hi)))
    (rational_prod_pos _ _ h.2.2.2.2)

lemma rich.direct (h : rich l s) (e : direct s ≠ 0) :
    0<residue l (direct s) ∧ residue l (direct s)<l^(direct s).card :=
  ⟨rational_prod_pos _ _ (fun i hi => sub_pos.mpr (h.2.2.1 i hi)),
    sub_pos.mp (loss_pos ⟨Multiset.card_pos.mpr e,fun _ => direct_pos s⟩ h.2.2.1)⟩

lemma loss_eval (l : ℚ) (c : Row) : eval l (lossPoly c) = cutLoss l c := by
  rw [lossPoly,eval_sub,eval_X_pow,terminal_eval,cutLoss]

lemma separate_l (c d : Row) : ∀ᶠ l in atTop,
    c.card=d.card → cutLoss l c=cutLoss l d → c=d := by
  by_cases e : c.card=d.card
  · by_cases k : c=d
    · exact Eventually.of_forall (fun _ _ _ => k)
    have hn : lossPoly c - lossPoly d ≠ 0 := by
      intro g
      rw [sub_eq_zero,lossPoly,lossPoly,e] at g
      exact k (terminal_injective (sub_right_injective g))
    have t : ∀ᶠ l in cofinite, ¬(lossPoly c - lossPoly d).IsRoot l := by
      rw [eventually_cofinite]
      simpa only [not_not] using finite_setOfPred_isRoot hn
    apply (t.filter_mono atTop_le_cofinite).mono
    intro l h _ he
    exact (h (by rw [Polynomial.IsRoot.def,eval_sub,loss_eval,loss_eval,he,sub_self])).elim
  exact Eventually.of_forall (fun _ i => (e i).elim)

def separates (l : ℚ) (A B : Multiset Row) :=
  ∀ c ∈ A, ∀ d ∈ B, c.card=d.card → cutLoss l c=cutLoss l d → c=d

lemma large_separates (A B : Multiset Row) : ∀ᶠ l in atTop, separates l A B :=
  (eventually_all_finite A.finite_toSet).mpr (fun c _ =>
    (eventually_all_finite B.finite_toSet).mpr (fun d _ => separate_l c d))

lemma sampling (s t u v : Side) : ∃ l, rich l s ∧ rich l t ∧ rich l u ∧ rich l v ∧
    separates l (zeroRows s+zeroRows t) (zeroRows u+zeroRows v) :=
  ((large_rich s).and ((large_rich t).and ((large_rich u).and ((large_rich v).and
    (large_separates _ _))))).exists

lemma sample_rows {p : ℕ} (h : separates l A B)
    (e : (RowRec.group A p).map (cutLoss l) = (RowRec.group B p).map (cutLoss l)) :
    RowRec.group A p = RowRec.group B p := by
  suffices aux : ∀ a b : Multiset Row, a ≤ RowRec.group A p → b ≤ RowRec.group B p →
      a.map (cutLoss l) = b.map (cutLoss l) → a=b from aux _ _ le_rfl le_rfl e
  intro a b
  induction a using Multiset.induction_on generalizing b with
  | empty => intro _ _ hb; exact (Multiset.map_eq_zero.mp hb.symm).symm
  | cons c a ih =>
    intro ha hb he
    have hc := Multiset.mem_filter.mp (Multiset.mem_of_le ha (Multiset.mem_cons_self _ _))
    have hg : cutLoss l c ∈ b.map (cutLoss l) := by rw [←he]; simp
    obtain ⟨d,hd,k⟩ := Multiset.mem_map.mp hg
    have hi := Multiset.mem_filter.mp (Multiset.mem_of_le hb hd)
    have g := h c hc.1 d hi.1 (hc.2.symm.trans hi.2) k.symm
    subst d
    obtain ⟨b',rfl⟩ := Multiset.exists_cons_of_mem hd
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.cons_inj_right] at he
    exact congrArg (c ::ₘ ·) (ih b' ((Multiset.le_cons_self _ _).trans ha)
      ((Multiset.le_cons_self _ _).trans hb) he)

end D7.State
