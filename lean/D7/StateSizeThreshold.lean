import D7.StateSizeRead

/-!
# Detecting the first size of the bare side

At marker one a bare side contributes zero exactly below its
minimum. An active opposite side contributes positively everywhere.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (group)

variable {p : ℕ} {s t u v : Side} {l : ℚ}

lemma bare_bright (h : effective s=0) (l : ℚ) : brightLoss l s = 1 := by
  simp [brightLoss,unpadded,(bare_parts h).1,(bare_parts h).2,residue]

lemma piece_pos (p : ℕ) {c : Row} (h : 0<cutLoss l c) : 0<piece p l 1 c := by
  unfold piece
  split <;> [exact h;split <;> positivity]

lemma visible_pos (p : ℕ) (h : rich l s) : 0<visibleR p l 1 s :=
  mul_pos h.positive (rational_prod_pos _ _ fun _ hc => piece_pos p (h.loss hc))

lemma visible_full (h : above (p+1) s) (l w : ℚ) :
    visibleR p l w s = brightLoss l s*w^(zeroRows s).card := by
  have e : (zeroRows s).map (piece p l w) = (zeroRows s).map (fun _ => w) := by
    apply Multiset.map_congr rfl
    intro c hc
    have k := h c hc
    simp [piece,show ¬ c.card<p by omega,show c.card≠p by omega]
  rw [visibleR,e,Multiset.map_const',Multiset.prod_replicate]

lemma above.weaken (h : above (p+1) s) : above p s :=
  fun i hi => le_trans (Nat.le_succ p) (h i hi)

lemma reaches (a : above p s) (b : ¬above (p+1) s) :
    ∃ c ∈ zeroRows s, c.card=p := by
  unfold above at b
  push Not at b
  obtain ⟨c,hc,g⟩ := b
  exact ⟨c,hc,le_antisymm (by omega) (a c hc)⟩

lemma active_short (b : positive t≠0) (p : ℕ) : ¬tall p t := fun k => b k.1

lemma Singular.regular_width (m : Singular s t u v) (hp : 0<p)
    (a : ¬tall p s) (b : ¬tall p t) (c : ¬tall p u) (d : ¬tall p v) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p := by
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  have e := ((reads_short hs a).mul (reads_short ht b)).equal
    ((reads_short hu c).mul (reads_short hv d)) (fun w => m.width_value p l w hp hs.1)
  rw [←payload_add,←payload_add] at e
  exact sample_rows k e

lemma bare_value_eq (k : effective s=0) (h : rich l s) :
    visibleR p l 1 s-visibleL p l 1 s=0 ↔ above (p+1) s := by
  constructor
  · intro e
    have a : above p s := by
      by_contra g
      have x : ¬tall p s := fun i => g i.2
      rw [visibleL,ite_eq_right x,sub_zero] at e
      exact (visible_pos p h).ne' e
    by_contra b
    obtain ⟨c,hc,n⟩ := reaches a b
    have i : 1<piece p l 1 c := by simpa [piece,n] using h.loss hc
    have j : ∀ d ∈ zeroRows s, 1≤piece p l 1 d := by
      intro d hd
      have g := a d hd
      rw [piece,ite_eq_right g.not_gt]
      split
      · exact le_add_of_nonneg_right (h.loss hd).le
      exact le_refl _
    have p1 : 1<((zeroRows s).map (piece p l 1)).prod := by
      obtain ⟨A,g⟩ := Multiset.exists_cons_of_mem hc
      rw [g] at j ⊢
      rw [Multiset.map_cons,Multiset.prod_cons]
      apply lt_of_lt_of_le i
      apply le_mul_of_one_le_right (zero_le_one.trans i.le)
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
      exact j d (Multiset.mem_cons_of_mem hd)
    rw [visibleL,ite_eq_left (show tall p s from ⟨(bare_parts k).2,a⟩),(bare_parts k).1,
      Multiset.card_zero,pow_zero,one_mul,one_pow,visibleR,bare_bright k,one_mul] at e
    exact p1.ne (sub_eq_zero.mp e).symm
  intro g
  rw [visible_full g,visibleL,ite_eq_left (show tall p s from ⟨(bare_parts k).2,g.weaken⟩),
    bare_bright k,(bare_parts k).1,Multiset.card_zero,pow_zero,sub_self]

lemma Singular.above (m : Singular s t u v) (a : positive t ≠ 0) (p : ℕ) :
    State.above p s ↔ State.above p u := by
  have one (t : Side) : State.above 1 t := fun _ hc => zero_size hc
  by_cases hp : p≤1
  · exact iff_of_true (fun _ hc => hp.trans (one s _ hc)) (fun _ hc => hp.trans (one u _ hc))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  obtain ⟨l,hs,ht,hu,hv,_⟩ := sampling s t u v
  have e := m.width_value p l 1 (by omega) hs.1
  have h {x : Side} (g : positive x ≠ 0) : visibleL p l 1 x = 0 := ite_eq_right (active_short g _)
  rw [h a,h (m.bright a),sub_zero,sub_zero] at e
  rw [←bare_value_eq m.es hs,←bare_value_eq m.eu hu]
  exact (mul_eq_zero_iff_right (visible_pos p ht).ne').symm.trans
    ((congrArg (· = 0) e).to_iff.trans (mul_eq_zero_iff_right (visible_pos p hv).ne'))

lemma Singular.larger (m : Singular s t u v) (a : positive t ≠ 0) (hp : 0<p)
    (b : ¬State.above p s) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p :=
  m.regular_width hp (fun h => b h.2) (active_short a p)
    (fun h => b ((m.above a p).mpr h.2)) (active_short (m.bright a) p)

end D7.State
